import IntegerDP

/-! Verified semantics of the exact annotated tree returned by the compiler. -/
namespace Gilbert.TaggedProof
open Gilbert.WidthDecision Gilbert.WidthTwo Gilbert.SPExact Gilbert.SPComplete
open Gilbert.GraphDecision Gilbert.IntervalProgram Gilbert.WidthProgram Gilbert.TaggedNet
open Gilbert.IntegerDP Finset

variable {V : Type*} [DecidableEq V] {S : Finset V} {u v : V} {t : TaggedNet.Tree V}

theorem realizes (h : TaggedNet.Valid t S u v) (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) :
    ∃ E, Listing D (keys t) (fun e => (w e : ℝ)) E ∧
      Realizes (view D w t) (leaves t) (fun io x c => Feas S E u v x c io) := by
  induction h with
  | @tip x y ne =>
    by_cases g : s(x,y) ∈ D
    · rw [view,if_pos g]
      have h : 0 ≤ (w s(x,y):ℝ) := by positivity
      refine ⟨[⟨x,y,w s(x,y)⟩],⟨?_,by simp,?_⟩,leaf ne h,fun M => leaf_cert M ne h,?_⟩
      · simp [key,keys,g]
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        rfl
      · intro M io N l
        exact (record_bound (leaf_cert M ne h io) (leaf ne h io)).trans (Nat.mul_le_mul_right _ l)
    · rw [view,if_neg g]
      refine ⟨[],⟨by simp [keys,g],by simp,by simp⟩,blank ne,fun M => FreeLeaf.free M ne,?_⟩
      intro M io N l
      exact (record_bound (FreeLeaf.free M ne io) (blank ne io)).trans (Nat.mul_le_mul_right _ l)
  | @par p q S T u v l r meet dis il ir =>
    obtain ⟨E,a,hp,cp,up⟩ := il
    obtain ⟨F,b,hq,cq,uq⟩ := ir
    have hu : u ∈ S ∩ T := by rw [meet]; simp
    have hv : v ∈ S ∩ T := by rw [meet]; simp
    have h : S ∩ T ⊆ {u,v} := by rw [meet]
    have ex := fun io => par (hp io) (hq io) hu hv h (endpoints (TaggedNet.project l) a) (endpoints (TaggedNet.project r) b)
    have ce : ∀ M io, Certified M (leaves p+leaves q) (fun x c => Feas (S ∪ T) (E++F) u v x c io) :=
      fun M io => par_cert (cp M io) (cq M io) (fun x i => par_iff S T E F u v
        hu hv h (endpoints (TaggedNet.project l) a) (endpoints (TaggedNet.project r) b) x i io)
    rw [view,leaves]
    refine ⟨E++F,WidthDecision.merge a b dis,ex,ce,?_⟩
    intro M io N k
    exact ⟨(record_bound (ce M io) (ex io)).trans (Nat.mul_le_mul_right _ k),
      up M io N (by omega),uq M io N (by omega)⟩
  | @ser p q S T u v x l r meet ne dis il ir =>
    obtain ⟨E,a,hp,cp,up⟩ := il
    obtain ⟨F,b,hq,cq,uq⟩ := ir
    obtain ⟨hu,hx,ux⟩ := ends (TaggedNet.project l)
    obtain ⟨hy,hv,xv⟩ := ends (TaggedNet.project r)
    have h : S ∩ T ⊆ {x} := by rw [meet]
    have ex := fun io => ser (hp io) (hq io) hu hx hy hv h ux xv ne (endpoints (TaggedNet.project l) a) (endpoints (TaggedNet.project r) b)
    have ce : ∀ M io, Certified M (leaves p+leaves q) (fun t c => Feas (S ∪ T) (E++F) u v t c io) :=
      fun M io => ser_cert (cp M io) (cq M io) (fun t i => ser_iff S T E F u x v
        hu hx hy hv h ux xv ne (endpoints (TaggedNet.project l) a) (endpoints (TaggedNet.project r) b) t i io)
    rw [view,leaves]
    refine ⟨E++F,WidthDecision.merge a b dis,ex,ce,?_⟩
    intro M io N k
    exact ⟨(record_bound (ce M io) (ex io)).trans (Nat.mul_le_mul_right _ k),
      up M io N (by omega),uq M io N (by omega)⟩

end Gilbert.TaggedProof
#print axioms Gilbert.TaggedProof.realizes
