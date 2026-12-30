import LocalLaw.GraphExcessSurgery

/-!
Independent extension to the pinned LocalLaw.BicyclicBallWitness construction.
The compact subgraph construction below follows the source theorem
HeightParentData.bicyclic_subgraph_of_two_edges, adding short root walks
inside the actual constructed graph; the upstream files are unchanged.
-/
noncomputable section
set_option maxHeartbeats 1800000
namespace LocalLaw.RadiusReview

local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {V : Type*}

def HasRadius [Fintype V] {G : SimpleGraph V} {o : V} {R : ℕ}
    (B : RootedBicyclicSubgraph G o R) : Prop :=
  ∀ v : B.vertices, ∃ p : B.graph.Walk v ⟨o, B.root_mem⟩, p.length ≤ R

-- Lift a walk whose entire edge/vertex subgraph is in P, preserving length.
theorem walk_subgraph_length {G : SimpleGraph V} (P : G.Subgraph) {u v : V}
    (p : G.Walk u v) (hu : u ∈ P.verts) (hv : v ∈ P.verts)
    (hp : p.toSubgraph ≤ P) :
    ∃ q : P.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c h p ih =>
    have htail : p.toSubgraph ≤ P := le_trans le_sup_right hp
    have hb : b ∈ P.verts := htail.1 p.start_mem_verts_toSubgraph
    obtain ⟨q, hq⟩ := ih hb hv htail
    have he : G.subgraphOfAdj h ≤ P := le_trans le_sup_left hp
    have hadj : P.coe.Adj ⟨a, hu⟩ ⟨b, hb⟩ := he.2 (by simp [h.ne])
    exact ⟨q.cons hadj, by simp only [SimpleGraph.Walk.length_cons, hq]⟩

theorem short_suffix {G : SimpleGraph V} (P : G.Subgraph) {u v o : V}
    (p : G.Walk u o) (hv : v ∈ P.verts) (ho : o ∈ P.verts)
    (hm : v ∈ p.support) (hp : p.toSubgraph ≤ P) {R : ℕ} (hlen : p.length ≤ R) :
    ∃ q : P.coe.Walk ⟨v, hv⟩ ⟨o, ho⟩, q.length ≤ R := by
  classical
  let p' := p.dropUntil v hm
  have hsub : p'.toSubgraph ≤ p.toSubgraph := by
    rw [← SimpleGraph.Walk.take_spec p hm, SimpleGraph.Walk.toSubgraph_append]
    exact le_sup_right
  obtain ⟨q, hq⟩ := walk_subgraph_length P p' hv ho (le_trans hsub hp)
  exact ⟨q, hq.trans_le ((p.length_dropUntil_le hm).trans hlen)⟩

variable [Fintype V]
theorem bicyclic_subgraph_of_two_edges_radius (D : HeightParentData V) (G : SimpleGraph V) (hTG : D.tree ≤ G)
    (R : ℕ) (hheight : ∀ v, D.height v ≤ R) (a b c d : V)
    (hab : G.Adj a b) (habT : ¬D.tree.Adj a b)
    (hcd : G.Adj c d) (hcdT : ¬D.tree.Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    ∃ B : RootedBicyclicSubgraph G D.root R, HasRadius B := by
  obtain ⟨pa, hpa⟩ := D.walk_to_root a
  obtain ⟨pb, hpb⟩ := D.walk_to_root b
  obtain ⟨pc, hpc⟩ := D.walk_to_root c
  obtain ⟨pd, hpd⟩ := D.walk_to_root d
  let P : D.tree.Subgraph := ((pa.toSubgraph ⊔ pb.toSubgraph) ⊔ pc.toSubgraph) ⊔ pd.toSubgraph
  have hAB := pa.toSubgraph_connected.sup pb.toSubgraph_connected
    ⟨D.root, pa.end_mem_verts_toSubgraph, pb.end_mem_verts_toSubgraph⟩
  have hABC := hAB.sup pc.toSubgraph_connected
    ⟨D.root, Or.inl pa.end_mem_verts_toSubgraph, pc.end_mem_verts_toSubgraph⟩
  have hP : P.Connected := hABC.sup pd.toSubgraph_connected
    ⟨D.root, Or.inl (Or.inl pa.end_mem_verts_toSubgraph), pd.end_mem_verts_toSubgraph⟩
  have hroot : D.root ∈ P.verts := Or.inl (Or.inl (Or.inl pa.end_mem_verts_toSubgraph))
  have ha : a ∈ P.verts := Or.inl (Or.inl (Or.inl pa.start_mem_verts_toSubgraph))
  have hb : b ∈ P.verts := Or.inl (Or.inl (Or.inr pb.start_mem_verts_toSubgraph))
  have hc : c ∈ P.verts := Or.inl (Or.inr pc.start_mem_verts_toSubgraph)
  have hd : d ∈ P.verts := Or.inr pd.start_mem_verts_toSubgraph
  let K := P.coe
  have hKconn : K.Connected := hP.coe
  have hKacyclic : K.IsAcyclic := by
    intro v p hp
    exact D.tree_isTree.IsAcyclic (p.map P.hom) (hp.map Subtype.val_injective)
  have hKtree : K.IsTree := ⟨hKconn, hKacyclic⟩
  have hEdgeSet : P.edgeSet.toFinset =
      ((pa.edges.toFinset ∪ pb.edges.toFinset) ∪ pc.edges.toFinset) ∪ pd.edges.toFinset := by
    ext e
    simp only [P, SimpleGraph.Subgraph.edgeSet_sup, Set.mem_toFinset, Set.mem_union,
      SimpleGraph.Walk.mem_edges_toSubgraph, Finset.mem_union, List.mem_toFinset]
  have hlenA : pa.edges.toFinset.card ≤ R := by
    exact pa.edges.toFinset_card_le.trans (by simpa only [SimpleGraph.Walk.length_edges, hpa] using hheight a)
  have hlenB : pb.edges.toFinset.card ≤ R := by
    exact pb.edges.toFinset_card_le.trans (by simpa only [SimpleGraph.Walk.length_edges, hpb] using hheight b)
  have hlenC : pc.edges.toFinset.card ≤ R := by
    exact pc.edges.toFinset_card_le.trans (by simpa only [SimpleGraph.Walk.length_edges, hpc] using hheight c)
  have hlenD : pd.edges.toFinset.card ≤ R := by
    exact pd.edges.toFinset_card_le.trans (by simpa only [SimpleGraph.Walk.length_edges, hpd] using hheight d)
  have hPcard : Nat.card P.edgeSet ≤ 4 * R := by
    have h₁ := Finset.card_union_le pa.edges.toFinset pb.edges.toFinset
    have h₂ := Finset.card_union_le (pa.edges.toFinset ∪ pb.edges.toFinset) pc.edges.toFinset
    have h₃ := Finset.card_union_le ((pa.edges.toFinset ∪ pb.edges.toFinset) ∪ pc.edges.toFinset) pd.edges.toFinset
    have hEq : Nat.card P.edgeSet = P.edgeSet.toFinset.card := by
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    rw [hEq, hEdgeSet]
    omega
  have hKcard : graphEdgeCount K ≤ 4 * R :=
    (Nat.card_congr (subgraphEdgeSetEquiv P)).le.trans hPcard
  let aS : P.verts := ⟨a, ha⟩
  let bS : P.verts := ⟨b, hb⟩
  let cS : P.verts := ⟨c, hc⟩
  let dS : P.verts := ⟨d, hd⟩
  have habS : aS ≠ bS := fun h => hab.ne (congrArg Subtype.val h)
  have hcdS : cS ≠ dS := fun h => hcd.ne (congrArg Subtype.val h)
  have hnew₁ : ¬K.Adj aS bS := fun h => habT (P.adj_sub h)
  have hnew₂ : ¬(K ⊔ SimpleGraph.edge aS bS).Adj cS dS := by
    rintro (hK | he)
    · exact hcdT (P.adj_sub hK)
    · have hs := (SimpleGraph.adj_edge aS bS).mp he
      have heq := congrArg (Sym2.map (fun v : P.verts => v.val)) hs.1
      exact hne heq
  let W := (K ⊔ SimpleGraph.edge aS bS) ⊔ SimpleGraph.edge cS dS
  have hKW : K ≤ W := le_trans le_sup_left le_sup_left
  have hWconn : W.Connected := hKconn.mono hKW
  have hWle : W ≤ G.induce P.verts := by
    apply sup_le
    · apply sup_le
      · intro x y hxy
        exact hTG (P.adj_sub hxy)
      · exact sup_eq_left.mp ((G.induce P.verts).sup_edge_of_adj hab)
    · exact sup_eq_left.mp ((G.induce P.verts).sup_edge_of_adj hcd)
  have hWedges : graphEdgeCount W = graphEdgeCount K + 2 := by
    have h₁ := graphEdgeCount_sup_new_edge K aS bS habS hnew₁
    have h₂ := graphEdgeCount_sup_new_edge (K ⊔ SimpleGraph.edge aS bS) cS dS hcdS hnew₂
    change graphEdgeCount ((K ⊔ SimpleGraph.edge aS bS) ⊔ SimpleGraph.edge cS dS) = _
    rw [h₂, h₁]
  have hWbound : graphEdgeCount W ≤ 4 * R + 2 := by omega
  have hEuler := connected_graph_excess_euler W hWconn
  have hTreeCard := (SimpleGraph.isTree_iff_connected_and_card.mp hKtree).2
  have hExcess : graphExcess W = 2 := by
    unfold graphEdgeCount at hWedges hKcard hEuler
    omega
  have hVertices : Nat.card P.verts ≤ 4 * R + 1 := by
    unfold graphEdgeCount at hKcard
    omega
  let B : RootedBicyclicSubgraph G D.root R :=
    ⟨P.verts, hroot, W, hWle, hWconn, hExcess, hWbound, hVertices⟩
  refine ⟨B, ?_⟩
  intro v
  change ∃ p : W.Walk v ⟨D.root, hroot⟩, p.length ≤ R
  have hv : v.val ∈ P.verts := v.property
  have hshort : ∃ p : K.Walk v ⟨D.root, hroot⟩, p.length ≤ R := by
    rcases hv with ((hv | hv) | hv) | hv
    · exact short_suffix P pa v.property hroot (by exact (SimpleGraph.Walk.mem_verts_toSubgraph pa).mp hv)
        (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)
        (by rw [hpa]; exact hheight a)
    · exact short_suffix P pb v.property hroot (by exact (SimpleGraph.Walk.mem_verts_toSubgraph pb).mp hv)
        (le_trans (le_trans le_sup_right le_sup_left) le_sup_left)
        (by rw [hpb]; exact hheight b)
    · exact short_suffix P pc v.property hroot (by exact (SimpleGraph.Walk.mem_verts_toSubgraph pc).mp hv)
        (le_trans le_sup_right le_sup_left) (by rw [hpc]; exact hheight c)
    · exact short_suffix P pd v.property hroot (by exact (SimpleGraph.Walk.mem_verts_toSubgraph pd).mp hv)
        le_sup_right (by rw [hpd]; exact hheight d)
  obtain ⟨p, hp⟩ := hshort
  exact ⟨p.mapLe hKW, by simpa only [SimpleGraph.Walk.length_map] using hp⟩

theorem bicyclic_subgraph_of_excess_radius (D : HeightParentData V) (G : SimpleGraph V)
    (hTG : D.tree ≤ G) (R : ℕ) (hheight : ∀ v, D.height v ≤ R)
    (hexcess : 2 ≤ graphExcess G) :
    ∃ B : RootedBicyclicSubgraph G D.root R, HasRadius B := by
  have hconn : G.Connected := D.tree_connected.mono hTG
  have hoff := off_tree_edge_count G D.tree hconn hTG D.tree_isTree
  have hcard : 2 ≤ Nat.card (G \ D.tree).edgeSet := by omega
  obtain ⟨a, b, c, d, hab, habT, hcd, hcdT, hne⟩ := two_off_tree_edges G D.tree hcard
  exact bicyclic_subgraph_of_two_edges_radius D G hTG R hheight a b c d hab habT hcd hcdT hne

theorem ball_bicyclic_subgraph_radius (G : SimpleGraph V) (o : V) (R : ℕ)
    (hexcess : 2 ≤ graphBallExcess G o R) :
    ∃ B : RootedBicyclicSubgraph (graphBall G o R) ⟨o, center_mem_graphBall G o R⟩ R,
      HasRadius B := by
  let D := ballHeightParentData G o R
  have hTG : D.tree ≤ graphBall G o R := D.tree_le _ (ballHeightParentData_parent_adj G o R)
  have hEx : 2 ≤ graphExcess (graphBall G o R) := by
    simpa only [graphBallExcess, graphExcess, SimpleGraph.edgeFinset_card,
      ← Nat.card_eq_fintype_card] using hexcess
  exact bicyclic_subgraph_of_excess_radius D _ hTG R (ballVertexHeight_le G o R) hEx

theorem retained_radius_witness_excess (G H : SimpleGraph V) (o : V) (R : ℕ)
    (B : RootedBicyclicSubgraph (graphBall G o R) ⟨o, center_mem_graphBall G o R⟩ R)
    (hrad : HasRadius B)
    (hretain : ∀ x y : B.vertices, B.graph.Adj x y → H.Adj x.val.val y.val.val) :
    2 ≤ graphBallExcess H o R := by
  let f : B.graph →g H :=
    { toFun := fun x => x.val.val, map_rel' := fun h => hretain _ _ h }
  have hmem (x : B.vertices) : f x ∈ graphBallVertices H o R := by
    obtain ⟨p, hp⟩ := hrad x
    have hd := H.edist_le (p.map f).reverse
    change H.edist o (f x) ≤ (R : ℕ∞)
    exact hd.trans (by simpa only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_map]
      using (show (p.length : ℕ∞) ≤ R from ENat.coe_le_coe.mpr hp))
  let e : B.graph →g graphBall H o R :=
    { toFun := fun x => ⟨f x, hmem x⟩, map_rel' := fun h => f.map_rel h }
  have he : Function.Injective e := by
    intro x y h
    have hxy := congrArg (fun z : graphBallVertices H o R => z.val) h
    change x.val.val = y.val.val at hxy
    exact Subtype.ext (Subtype.ext hxy)
  have h := connected_embedding_graphExcess_le _ _ B.connected (graphBall_connected H o R) e he
  rw [B.excess_two] at h
  simpa only [graphBallExcess, graphExcess, SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card] using h

theorem ball_bicyclic_pattern_retained (G : SimpleGraph V) (o : V) (R : ℕ)
    (hexcess : 2 ≤ graphBallExcess G o R) :
    ∃ n : ℕ, ∃ H : SimpleGraph (Fin n), ∃ f : Fin n ↪ V,
      n ≤ 4 * R + 1 ∧ H.Connected ∧ graphExcess H = 2 ∧ graphEdgeCount H ≤ 4 * R + 2 ∧
        H.map f ≤ G ∧ (∀ i, f i ∈ graphBallVertices G o R) ∧ (∃ i, f i = o) ∧
          (∀ G' : SimpleGraph V, H.map f ≤ G' → 2 ≤ graphBallExcess G' o R) := by
  obtain ⟨B, hrad⟩ := ball_bicyclic_subgraph_radius G o R hexcess
  let S := B.vertices
  let n := Fintype.card S
  let E := Fintype.equivFin S
  let H := B.graph.map E.toEmbedding
  let J : S ↪ V :=
    { toFun := fun v => v.val.val
      inj' := by
        intro x y h
        apply Subtype.ext
        exact Subtype.ext h }
  let f : Fin n ↪ V := E.symm.toEmbedding.trans J
  have he : B.graph ≃g H := SimpleGraph.Iso.map E B.graph
  have hn : n ≤ 4 * R + 1 := by
    simpa only [n, S, Nat.card_eq_fintype_card] using B.vertices_le
  have hconn : H.Connected := he.connected_iff.mp B.connected
  have hEx : graphExcess H = 2 := (graphExcess_iso he).symm.trans B.excess_two
  have hEdges : graphEdgeCount H ≤ 4 * R + 2 :=
    (mappedPattern_edgeCount B.graph E.toEmbedding).le.trans B.edges_le
  have hsub : H.map f ≤ G := by
    apply (mappedPattern_le_iff _ _ _).mpr
    intro i j hij
    obtain ⟨x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj E.toEmbedding B.graph i j).mp hij
    have hi : E.symm i = x := by rw [← hx]; exact E.symm_apply_apply x
    have hj : E.symm j = y := by rw [← hy]; exact E.symm_apply_apply y
    change G.Adj (J (E.symm i)) (J (E.symm j))
    rw [hi, hj]
    exact B.le_graph hxy
  have hBall : ∀ i, f i ∈ graphBallVertices G o R := by
    intro i
    exact (E.symm i).val.property
  have hRoot : ∃ i, f i = o := by
    let rootS : S := ⟨⟨o, center_mem_graphBall G o R⟩, B.root_mem⟩
    refine ⟨E rootS, ?_⟩
    change J (E.symm (E rootS)) = o
    rw [E.symm_apply_apply]
    rfl
  refine ⟨n, H, f, hn, hconn, hEx, hEdges, hsub, hBall, hRoot, ?_⟩
  intro G' hG'
  apply retained_radius_witness_excess G G' o R B hrad
  intro u v huv
  have hm : H.Adj (E u) (E v) := SimpleGraph.map_adj_apply.mpr huv
  have hh := (mappedPattern_le_iff H f G').mp hG' (E u) (E v) hm
  change G'.Adj (J (E.symm (E u))) (J (E.symm (E v))) at hh
  rw [E.symm_apply_apply, E.symm_apply_apply] at hh
  exact hh


#print axioms ball_bicyclic_pattern_retained
#print axioms short_suffix
#print axioms ball_bicyclic_subgraph_radius
#print axioms retained_radius_witness_excess
end LocalLaw.RadiusReview
