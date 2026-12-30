import SpielmanISMPDegenerateRoundBounded
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace ISMPDegenerateRound
open Set Finset
open scoped BigOperators
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev X (J : Type*) [Fintype J] := EuclideanSpace ℝ J

def sourceRows (M : I → J → ℝ) : X J →L[ℝ] Y (I ⊕ J) :=
  ({toFun := fun x i => match i with
     | Sum.inl k => ∑ j, M k j * x j
     | Sum.inr j => -x j
    map_add' := by
      intro x y; ext i; cases i <;> simp [mul_add, sum_add_distrib] <;> ring
    map_smul' := by
      intro t x; ext i
      cases i with
      | inl k =>
        change (∑ j, M k j * (t*x j)) = t * ∑ j, M k j*x j
        rw [mul_sum]; apply sum_congr rfl; intro j hj; ring
      | inr j => change -(t*x j)=t*(-x j); ring} :
        X J →ₗ[ℝ] Y (I ⊕ J)).toContinuousLinearMap

def sourceRhs (b : I → ℝ) : Y (I ⊕ J)
 | Sum.inl i => b i
 | Sum.inr _ => 0

def sourceObjective (c : J → ℝ) : X J →L[ℝ] ℝ :=
  ({ toFun := fun x => ∑ j, c j * x j
     map_add' := by intro x y; simp [mul_add,sum_add_distrib]
     map_smul' := by
       intro t x
       change (∑ j, c j * (t*x j)) = t * ∑ j, c j*x j
       rw [mul_sum]; apply sum_congr rfl; intro j hj; ring} :
       X J →ₗ[ℝ] ℝ).toContinuousLinearMap

def sourceFeasible (M:I→J→ℝ) (b:I→ℝ) (x:X J):Prop :=
  (∀i, ∑j,M i j*x j≤b i) ∧ (∀j,0≤x j)

theorem source_feasible_iff (M:I→J→ℝ) (b:I→ℝ) (x:X J):
    feasible (sourceRows M) (sourceRhs b) x ↔ sourceFeasible M b x := by
  constructor
  · intro h
    constructor
    · intro i
      have hh:=h (Sum.inl i)
      change 0≤b i-∑j,M i j*x j at hh
      linarith
    · intro j
      have hh:=h (Sum.inr j)
      change 0≤0-(-x j) at hh
      linarith
  · rintro ⟨h1,h2⟩ i
    cases i with
    | inl k => change 0≤b k-∑j,M k j*x j; linarith [h1 k]
    | inr j => change 0≤0-(-x j); linarith [h2 j]

/-- Exact nonnegative-variable source LP and all maximizing tie choices. -/
theorem source_degenerate_delta (M:I→J→ℝ) (b:I→ℝ) (c:J→ℝ)
    (hf:∃x:X J,sourceFeasible M b x)
    (hb:BddAbove {v:ℝ|∃x:X J,sourceFeasible M b x ∧ (∑j,c j*x j)=v}):
    let A:=sourceRows M
    let B:Y (I⊕J):=sourceRhs b
    let C:=sourceObjective c
    let opt:=sSup {v:ℝ|∃x:X J,sourceFeasible M b x ∧ (∑j,c j*x j)=v}
    0<extendedDelta A B C opt ∧ extendedDelta A B C opt≤1 ∧
    ∀x:X J,sourceFeasible M b x → opt-(∑j,c j*x j)<extendedDelta A B C opt →
       (validCandidates A B x).Nonempty ∧
       (candidates A B x).card≤Fintype.card I+Fintype.card J+2 ∧
       ∀z∈validCandidates A B x,(∀w∈validCandidates A B x,C w≤C z)→
         sourceFeasible M b z ∧ (∑j,c j*z j)=opt := by
  classical
  dsimp only
  have hf':∃x:X J,feasible (sourceRows M) (sourceRhs b) x:=by
    obtain ⟨x,hx⟩:=hf
    exact ⟨x,(source_feasible_iff M b x).2 hx⟩
  have hv : values (sourceRows M) (sourceRhs b) (sourceObjective c)=
      {v:ℝ|∃x:X J,sourceFeasible M b x ∧ (∑j,c j*x j)=v} := by
    ext v
    change (∃x:X J,feasible (sourceRows M) (sourceRhs b) x ∧ (∑j,c j*x j)=v) ↔ _
    simp only [source_feasible_iff, Set.mem_setOf_eq]
  have hb':BddAbove (values (sourceRows M) (sourceRhs b) (sourceObjective c)):=hv ▸ hb
  have h := extended_delta_bounded_feasible (sourceRows M) (sourceRhs b) (sourceObjective c) hf' hb'
  dsimp only at h
  rw [hv] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx hg
  have hxx := (source_feasible_iff M b x).2 hx
  have hgood := h.2.2 x hxx hg
  have hm := actualChoice_max (sourceRows M) (sourceRhs b) (sourceObjective c) x hxx
  refine ⟨validCandidates_nonempty _ _ _ hxx,?_,?_⟩
  · simpa [Fintype.card_sum] using candidates_card (sourceRows M) (sourceRhs b) x
  · intro z hz hmax
    have hzfeas := (Finset.mem_filter.mp hz).2
    refine ⟨(source_feasible_iff M b z).1 hzfeas,?_⟩
    change sourceObjective c z = _
    rw [←hgood.2]
    exact le_antisymm (hm.2 z hz) (hmax _ hm.1)

#print axioms source_feasible_iff
#print axioms source_degenerate_delta
end
end ISMPDegenerateRound
