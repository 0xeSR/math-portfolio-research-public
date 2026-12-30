import PlaneColumns
import PlaneKernel
/-! The two rows in which a column can occur are determined by the
kind of edge. Degenerate occurrences can cancel. -/
namespace Gilbert.PlaneSparse
open Gilbert.SixSite Gilbert.SixGraph Gilbert.PlaneParity Gilbert.PlaneRim Gilbert.PlaneChecks
open Gilbert.PlaneColumns Gilbert.SixTags SimpleGraph Finset
open scoped Classical

variable {V C : Type} [LinearOrder V] [Fintype V] {H : SimpleGraph V}
    {L : Layout H} (P : Frame L C) {e : Sym2 (Y H)}

noncomputable def around (i : Loc V) : Row H C :=
  if h : i ∈ Set.range (pos L) then flap h.choose else outer (P.colour i)

lemma around_used (d : H.Dart) : around P (pos L d) = flap d := by
  have h : pos L d ∈ Set.range (pos L) := ⟨d,rfl⟩
  rw [around,dif_pos h,position L h.choose_spec]

/-- The two choices of rows for each kind of edge. -/
def Visible (e : Sym2 (Y H)) (b : Bool) (r : Row H C) :=
  (∃ v, tag L e = .inr (.inl v) ∧
    (if b then r = cent v else ∃ i, border (PlaneParity.single e) i ≠ 0 ∧ r = around P i)) ∨
  (∃ d, tag L e = .inl d ∧ r = if b then flap d else PlaneChecks.band (ascend d)) ∨
  (∃ d, strand L (PlaneParity.single e) d ≠ 0 ∧
    r = if b then PlaneChecks.band (ascend d) else outer (P.colour (pos L d)))

lemma only {b : Bool} {r s : Row H C} (a : Visible P e b r) (k : Visible P e b s) : r=s := by
  rcases a with ⟨v,h,q⟩|⟨d,h,q⟩|⟨d,h,q⟩ <;> rcases k with ⟨w,g,t⟩|⟨f,g,t⟩|⟨f,g,t⟩
  · have eq : v=w := Sum.inl.inj (Sum.inr.inj (h.symm.trans g))
    subst w
    cases b
    · simp only [Bool.false_eq_true,if_false] at q t
      obtain ⟨i,x,rfl⟩ := q
      obtain ⟨j,y,rfl⟩ := t
      rw [rim_unique x y]
    · exact Eq.trans (by simpa using q : r=cent v) (Eq.symm (by simpa using t))
  · rw [h] at g; contradiction
  · have z := (strand_key L f g).1; rw [h] at z; simp at z
  · rw [h] at g; contradiction
  · have eq : d=f := Sum.inl.inj (h.symm.trans g)
    subst f; exact q.trans t.symm
  · have z := (strand_key L f g).1; rw [h] at z; contradiction
  · have z := (strand_key L d h).1; rw [g] at z; simp at z
  · have z := (strand_key L d h).1; rw [g] at z; contradiction
  · rw [strand_unique L h g] at q; exact q.trans t.symm

lemma seen_rim (i : Loc V) (h : border (PlaneParity.single e) i ≠ 0) :
    Visible P e false (around P i) := by
  obtain ⟨j,_,z⟩ := rim_origin i h
  exact Or.inl ⟨_,side_key L _ _ z,by simp only [Bool.false_eq_true,if_false]; exact ⟨i,h,rfl⟩⟩

lemma nz {x y : Bit} (a : x+y ≠ 0) : x≠0 ∨ y≠0 := by
  by_contra! m
  exact a (by simp [m.1,m.2])

lemma classified {r : Row H C} (h : test P (PlaneParity.single e) r ≠ 0) :
    ∃ b, Visible P e b r := by
  rcases r with v|d|d|c
  · have m : ∃ i, data (PlaneParity.single e) v i ≠ 0 := by
      by_contra! k
      exact h (by simp [test,sum7,k])
    obtain ⟨i,a⟩ := m
    exact ⟨true,Or.inl ⟨_,side_key L _ _ a,by simp [cent]⟩⟩
  · change ear L (PlaneParity.single e) d ≠ 0 at h
    rcases nz h with m|m
    · exact ⟨true,Or.inr (Or.inl ⟨d,short_key L d m,rfl⟩)⟩
    · exact ⟨false,by simpa only [around_used,flap] using seen_rim P _ m⟩
  · change strip L (PlaneParity.single e) d ≠ 0 at h
    rw [strip] at h
    split at h
    · rename_i k
      obtain ⟨a,b⟩ := ascend_eq d k
      rcases nz h with x|y
      · rcases nz x with m|m
        · exact ⟨true,Or.inr (Or.inr ⟨d,m,by simp [a,PlaneChecks.band]⟩)⟩
        · exact ⟨true,Or.inr (Or.inr ⟨d.symm,m,by simp [b,PlaneChecks.band]⟩)⟩
      · rcases nz y with m|m
        · exact ⟨false,Or.inr (Or.inl ⟨d,short_key L d m,by simp [a,PlaneChecks.band]⟩)⟩
        · exact ⟨false,Or.inr (Or.inl ⟨d.symm,short_key L d.symm m,by simp [b,PlaneChecks.band]⟩)⟩
    · exact (h rfl).elim
  · have m : ∃ i, P.colour i = c ∧ PlaneChecks.lift L (PlaneParity.single e) i ≠ 0 := by
      by_contra! k
      apply h
      apply sum_eq_zero
      intro i _
      split
      · exact k _ (by assumption)
      · rfl
    obtain ⟨i,rfl,a⟩ := m
    by_cases k : i ∈ Set.range (pos L)
    · obtain ⟨d,rfl⟩ := k
      rw [used] at a
      exact ⟨false,Or.inr (Or.inr ⟨d,a,rfl⟩)⟩
    · rw [PlaneChecks.empty _ _ _ k] at a
      have b := seen_rim P i a
      rw [around,dif_neg k] at b
      exact ⟨false,b⟩

theorem certificate : Certificate (graph L) (test P) := by
  refine ⟨linear P,PlaneKernel.kernel P,?_⟩
  intro e i j k a b c
  obtain ⟨x,l⟩ := classified P a
  obtain ⟨y,m⟩ := classified P b
  obtain ⟨z,n⟩ := classified P c
  have h : x=y ∨ x=z ∨ y=z := by cases x <;> cases y <;> cases z <;> simp
  rcases h with rfl|rfl|rfl
  · exact Or.inl (only P l m)
  · exact Or.inr (Or.inl (only P l n))
  · exact Or.inr (Or.inr (only P m n))

theorem two_basis [Fintype C] [DecidableRel H.Adj] (P : Frame L C) :
    TwoBasis (graph L) :=
  ⟨Row H C,⟨inferInstance⟩,test P,certificate P⟩

end Gilbert.PlaneSparse
#print axioms Gilbert.PlaneSparse.certificate
#print axioms Gilbert.PlaneSparse.two_basis
