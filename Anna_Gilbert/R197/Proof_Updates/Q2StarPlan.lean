import Q2RawDecomp
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2StarPlan
open Q2GraphGlue Q2GraphNames Q2IntervalPlan Q2GraphWalk Q2PlanConstruct Q2RawDecomp
def StarGood {U : Type} : {A : Fin 3→U}→NamedPlan U A→Prop
| _,.base _ => True
| _,.step p _ es out => StarGood p ∧ (∃ drop,out=outOf drop) ∧
  ∀ e∈es,∃ i,(e.left=none ∧ e.right=some i) ∨ (e.right=none ∧ e.left=some i)

theorem pick_drop {U : Type} (f : Option (Fin 3)→U)
    (hf : ∀ i j,f i=f j→i=j) (L : List U) (hlen : L.length≤3)
    (hcover : ∀ v∈L,∃ i,f i=v) :
    ∃ drop : Option (Fin 3), ∀ v∈L, ∃ i,f (outOf drop i)=v := by
  classical
  have hnd : (indexFour.map f).Nodup := by
    have hh : indexFour.Nodup := by decide
    rw [List.Nodup,List.pairwise_map]
    exact hh.imp (fun hn he => hn (hf _ _ he))
  have hdrop : ∃ i : Option (Fin 3), f i∉L := by
    by_cases h : ∃ i : Option (Fin 3), f i∉L
    · exact h
    · exfalso
      have hsub : indexFour.map f ⊆ L := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
        by_cases hiL : f i∈L
        · exact hiL
        · exact False.elim (h ⟨i,hiL⟩)
      have hh := hnd.length_le_of_subset hsub
      simp [indexFour] at hh
      omega
  obtain ⟨drop,hd⟩ := hdrop
  refine ⟨drop,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := hcover v hv
  have hne : i≠drop := by intro he; subst i; exact hd (hi ▸ hv)
  obtain ⟨j,hj⟩ := outOf_covers drop i hne
  exact ⟨j,by rw [hj,hi]⟩

theorem finish_star_plan {U : Type} [DecidableEq U] (D : Decomp U) (P S : List U)
    (he : ordered D=P++S) {A : Fin 3→Sum U (Fin 3)} (p : NamedPlan (Sum U (Fin 3)) A)
    (hg : p.good) (hs : StarGood p) (hn : ∀ u,Sum.inl u∈p.names ↔ u∈P)
    (hE : p.edges.Perm ((processed D P).map (Edge.map Sum.inl)))
    (hC : Covers A (nextLive D P S)) :
    ∃ A' : Fin 3→Sum U (Fin 3),∃ p' : NamedPlan (Sum U (Fin 3)) A',
      p'.good ∧ StarGood p' ∧ p'.edges.Perm (D.edges.map (Edge.map Sum.inl)) ∧
      p'.names.length=p.names.length+S.length := by
  induction S generalizing P A with
  | nil =>
    have hh : processed D P=D.edges := by
      unfold processed
      apply List.filter_eq_self.mpr
      intro e hedge
      have hends := D.edge_ends e hedge
      have h1 := (ordered_mem D e.left).mpr hends.1
      have h2 := (ordered_mem D e.right).mpr hends.2
      rw [he,List.append_nil] at h1 h2
      simp [closed,h1,h2]
    exact ⟨A,p,hg,hs,by simpa [hh] using hE,by simp⟩
  | cons x S ih =>
    have horder' : ordered D=(P++[x])++S := by simpa [List.append_assoc] using he
    have hnd := ordered_nodup D
    rw [he,List.nodup_append] at hnd
    have hxp : x∉P := by
      intro hx
      exact hnd.2.2 x hx x (by simp) rfl
    have hxfresh : Sum.inl x∉p.names := fun h => hxp ((hn x).mp h)
    have hcov : Covers A (live D P x) := hC
    let f := NamedLift A (Sum.inl x)
    have hlocal : ∀ e∈(added D P x).map (Edge.map (Sum.inl : U→Sum U (Fin 3))),
          (∃ a,f a=e.left) ∧ (∃ b,f b=e.right) := by
      intro e he'
      obtain ⟨e',headd,rfl⟩ := List.mem_map.mp he'
      rcases added_endpoints D P S x he e' headd with h|h
      · obtain ⟨i,hi⟩ := hcov _ h.2
        exact ⟨⟨none,by change Sum.inl x=Sum.inl e'.left; rw [h.1]⟩,
          ⟨some i,hi⟩⟩
      · obtain ⟨i,hi⟩ := hcov _ h.2
        exact ⟨⟨some i,hi⟩,⟨none,by change Sum.inl x=Sum.inl e'.right;rw [h.1]⟩⟩
    obtain ⟨es,hes⟩ := lift_edges f _ hlocal
    have hbound : ((nextLive D (P++[x]) S).map (Sum.inl : U→Sum U (Fin 3))).length≤3 := by
      simpa using nextLive_bound D (P++[x]) S horder'
    have hcover : ∀ v∈(nextLive D (P++[x]) S).map (Sum.inl : U→Sum U (Fin 3)),∃ i,f i=v := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact transition_cover D P S x he A hcov u hu
    obtain ⟨drop,houtcover⟩ := pick_drop f (four_injective p (Sum.inl x) (active_injective p hg) hxfresh) _ hbound hcover
    let out := outOf drop
    let p' := p.step (Sum.inl x) es out
    have hg' : p'.good := ⟨hg,hxfresh,outOf_injective drop⟩
    have hs' : StarGood p' := by
      refine ⟨hs,⟨drop,rfl⟩,?_⟩
      intro e he'
      have hm : Edge.map f e∈(added D P x).map (Edge.map (Sum.inl : U→Sum U (Fin 3))) := by
        rw [←hes]
        exact List.mem_map.mpr ⟨e,he',rfl⟩
      obtain ⟨d,hd,hde⟩:=List.mem_map.mp hm
      have hfi:=four_injective p (Sum.inl x) (active_injective p hg) hxfresh
      have hleft:=congrArg Edge.left hde
      have hright:=congrArg Edge.right hde
      change Sum.inl d.left=f e.left at hleft
      change Sum.inl d.right=f e.right at hright
      rcases added_endpoints D P S x he d hd with ha|ha
      · obtain ⟨i,hi⟩:=hcov _ ha.2
        have h1 : f none=f e.left := by change Sum.inl x=f e.left; rw [←ha.1]; exact hleft
        have h2 : f (some i)=f e.right := by change A i=f e.right; rw [hi]; exact hright
        exact ⟨i,Or.inl ⟨(hfi _ _ h1).symm,(hfi _ _ h2).symm⟩⟩
      · obtain ⟨i,hi⟩:=hcov _ ha.2
        have h1 : f none=f e.right := by change Sum.inl x=f e.right; rw [←ha.1]; exact hright
        have h2 : f (some i)=f e.left := by change A i=f e.left; rw [hi]; exact hleft
        exact ⟨i,Or.inr ⟨(hfi _ _ h1).symm,(hfi _ _ h2).symm⟩⟩
    have hn' : ∀ u, Sum.inl u∈p'.names ↔ u∈P++[x] := by
      intro u
      change Sum.inl u∈Sum.inl x::p.names ↔ _
      simp only [List.mem_cons,Sum.inl.injEq,hn,List.mem_append,List.mem_nil_iff,or_false]
      exact Or.comm
    have hE' : p'.edges.Perm ((processed D (P++[x])).map (Edge.map Sum.inl)) := by
      change (p.edges++es.map (Edge.map f)).Perm _
      rw [hes]
      have h1 := hE.append_right ((added D P x).map (Edge.map Sum.inl))
      have h2 := (processed_split D P x).map (Edge.map (Sum.inl : U→Sum U (Fin 3)))
      rw [List.map_append] at h2
      exact h1.trans h2
    have hC' : Covers (fun i => f (out i)) (nextLive D (P++[x]) S) := by
      intro u hu
      exact houtcover (Sum.inl u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨A',q,hq,hqs,hqe,hql⟩ := ih (P++[x]) horder' p' hg' hs' hn' hE' hC'
    refine ⟨A',q,hq,hqs,hqe,?_⟩
    rw [hql]
    change (Sum.inl x::p.names).length+S.length=p.names.length+(x::S).length
    simp only [List.length_cons]
    omega

theorem construct_star_plan {U : Type} [DecidableEq U] (D : Decomp U) :
    ∃ A : Fin 3→Sum U (Fin 3),∃ p : NamedPlan (Sum U (Fin 3)) A,
      p.good ∧ StarGood p ∧ p.edges.Perm (D.edges.map (Edge.map Sum.inl)) ∧
      p.names.length=3+D.vertices.length := by
  let p : NamedPlan (Sum U (Fin 3)) (fun i => Sum.inr i) := .base _
  have hg : p.good := by
    intro i j h
    exact Sum.inr.inj h
  have hn : ∀ u : U,Sum.inl u∈p.names ↔ u∈([]:List U) := by
    intro u
    change Sum.inl u ∈ List.ofFn (fun i : Fin 3=> Sum.inr i) ↔ _
    simp
  have hE : p.edges.Perm ((processed D []).map (Edge.map Sum.inl)) := by
    simp [p,NamedPlan.edges,processed,closed]
  have hC : Covers (fun i => Sum.inr i) (nextLive D [] (ordered D)) := by
    cases h : ordered D with
    | nil => simp [Covers,nextLive]
    | cons x S => simp [Covers,nextLive,live]
  obtain ⟨A,q,hq,hqs,hqe,hql⟩ := finish_star_plan D [] (ordered D) (by simp) p hg True.intro hn hE hC
  refine ⟨A,q,hq,hqs,hqe,?_⟩
  rw [hql]
  change (List.ofFn (fun i : Fin 3 => (Sum.inr i : Sum U (Fin 3)))).length+(ordered D).length=3+D.vertices.length
  simp [ordered]


#print axioms pick_drop
#print axioms finish_star_plan
#print axioms construct_star_plan
end Q2StarPlan
