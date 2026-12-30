import ERTransfer
/-! The ambient graph and the relabeled largest component.
All pair counts use ordered pairs and include the diagonal. -/
namespace Gilbert.ERGeometry
open Gilbert.ERLaw Gilbert.ERTransfer Gilbert.GiantLimit Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma lift (C : G.ConnectedComponent) {u v : Fin n} (p : G.Walk u v)
    (a : u ∈ C) (b : v ∈ C) :
    ∃ q : C.toSimpleGraph.Walk ⟨u,a⟩ ⟨v,b⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | @cons u v w e p ih =>
    have m : v ∈ C := C.mem_supp_of_adj_mem_supp a e
    obtain ⟨q,l⟩ := ih m b
    have g : C.toSimpleGraph.Adj ⟨u,a⟩ ⟨v,m⟩ := e
    exact ⟨q.cons g,by simp [l]⟩

lemma same (C : G.ConnectedComponent) (x y : C) :
    C.toSimpleGraph.dist x y = G.dist x.val y.val := by
  obtain ⟨p,h⟩ := (C.reachable_of_mem_supp x.property y.property).exists_walk_length_eq_dist
  obtain ⟨q,l⟩ := lift C p x.property y.property
  obtain ⟨r,m⟩ := C.connected_toSimpleGraph.exists_walk_length_eq_dist x y
  apply le_antisymm
  · exact (dist_le q).trans (l.trans h).le
  · simpa [m] using dist_le (r.map C.toSimpleGraph_hom)

def Embeds (s : Sample) (G : SimpleGraph (Fin n)) :=
  ∃ f : Fin s.N ↪ Fin n, ∀ x y, G.Reachable (f x) (f y) ∧
    s.G.dist x y = G.dist (f x) (f y)

lemma embeds (C : G.ConnectedComponent) : Embeds (relabel C) G := by
  letI : Fintype C := Fintype.ofFinite _
  let e := Fintype.equivFin C
  let H := C.toSimpleGraph.comap e.symm
  let f : Fin (Fintype.card C) ↪ Fin n :=
    ⟨fun i => (e.symm i).val,fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  let g : C.toSimpleGraph →g H :=
    { toFun := e
      map_rel' := by
        intro x y a
        change C.toSimpleGraph.Adj (e.symm (e x)) (e.symm (e y))
        simpa using a }
  let r : H →g C.toSimpleGraph := { toFun := e.symm, map_rel' := id }
  refine ⟨f,fun x y => ⟨C.reachable_of_mem_supp (e.symm x).property (e.symm y).property,?_⟩⟩
  change H.dist x y = G.dist (e.symm x).val (e.symm y).val
  rw [← same C]
  obtain ⟨p,a⟩ := C.connected_toSimpleGraph.exists_walk_length_eq_dist (e.symm x) (e.symm y)
  obtain ⟨q,b⟩ := (Connected.map g e.surjective C.connected_toSimpleGraph).exists_walk_length_eq_dist x y
  apply le_antisymm
  · simpa [g,a] using dist_le (p.map g)
  · simpa [r,b] using dist_le (q.map r)

noncomputable def pairs (G : SimpleGraph (Fin n)) :=
  univ.filter fun p : Fin n × Fin n => G.Reachable p.1 p.2
noncomputable def close (G : SimpleGraph (Fin n)) (D : ℕ) :=
  (pairs G).filter fun p => G.dist p.1 p.2 ≤ D

lemma large (b : SampleSpace n) (a : 0 < n) :
    (pairs (graph b)).card ≤ n*(giant b).N := by
  obtain ⟨C,_,h,m⟩ := giant_max b a
  let G := graph b
  have single (x : Fin n) :
      (univ.filter fun y => G.Reachable x y).card ≤ (giant b).N := by
    let S := univ.filter fun y => G.Reachable x y
    let D := G.connectedComponentMk x
    have g : S ⊆ D.supp.toFinset := by
      intro y hy
      rw [Set.mem_toFinset]
      exact ConnectedComponent.sound (mem_filter.mp hy).2.symm
    rw [h]
    refine (card_le_card g).trans (le_trans ?_ (m D))
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card]
    exact le_rfl
  change (univ.filter (fun p : Fin n × Fin n => G.Reachable p.1 p.2)).card ≤ _
  have z : (univ.filter (fun p : Fin n × Fin n => G.Reachable p.1 p.2)).card =
      ∑ p : Fin n × Fin n, if G.Reachable p.1 p.2 then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
  rw [z,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin n, (giant b).N := by
      apply sum_le_sum
      intro x _
      rw [sum_boole,Nat.cast_id]
      exact single x
    _ = _ := by simp

lemma far_bound (b : SampleSpace n) (a : 0 < n) (u ε : ℝ) :
    far u ε n (giant b) + ((close (graph b) (radius u ε n)).card : ℝ) ≤
      (pairs (graph b)).card := by
  obtain ⟨C,h,_,_⟩ := giant_max b a
  obtain ⟨f,p⟩ := (show Embeds (giant b) (graph b) by rw [h]; exact embeds C)
  let S := univ.filter fun z : Fin (giant b).N × Fin (giant b).N =>
    radius u ε n < (giant b).G.dist z.1 z.2
  let F := f.prodMap f
  let A := close (graph b) (radius u ε n)
  have sub : S.map F ⊆ pairs (graph b) \ A := by
    intro x hx
    obtain ⟨⟨v,w⟩,k,rfl⟩ := mem_map.mp hx
    obtain ⟨r,e⟩ := p v w
    have l : radius u ε n < (giant b).G.dist v w := (mem_filter.mp k).2
    rw [e] at l
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,fun m => l.not_ge (mem_filter.mp m).2⟩
  have j := card_le_card sub
  rw [card_map,card_sdiff_of_subset (show A ⊆ pairs (graph b) from filter_subset _ _)] at j
  have k : A.card ≤ (pairs (graph b)).card := card_le_card (filter_subset _ _)
  have l : S.card + A.card ≤ (pairs (graph b)).card := by omega
  change (S.card:ℝ) + A.card ≤ ((pairs (graph b)).card:ℝ)
  exact_mod_cast l

end Gilbert.ERGeometry
#print axioms Gilbert.ERGeometry.large
#print axioms Gilbert.ERGeometry.far_bound
