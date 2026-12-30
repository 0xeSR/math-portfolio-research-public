import SpielmanISMPDegenerateRoundFeasibility
import SpielmanISMPDegenerateRoundWeakFarkas
import SpielmanISMPDegenerateRoundActual
namespace ISMPDegenerateRound
open Set Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {I E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def tangentForm (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x:E):E→ₗ[ℝ]Y (Option I) where
  toFun d j:=match j with
    | none => -c d
    | some i => activeMap A b x d i
  map_add' d e:=by ext j; cases j <;> simp [map_add] <;> ring
  map_smul' t d:=by ext j; cases j <;> simp [map_smul,smul_eq_mul] <;> ring

def relaxedRhs (r:ℝ):Y (Option I):=fun j=>match j with
  | none=>-1
  | some _=>r

lemma tangentForm_none (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x d:E):
    tangentForm A b c x d none= -c d:=rfl
lemma tangentForm_some (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x d:E)(i:I):
    tangentForm A b c x d (some i)=activeMap A b x d i:=rfl
lemma relaxedRhs_none(r:ℝ):relaxedRhs (I:=I) r none= -1:=rfl
lemma relaxedRhs_some(r:ℝ)(i:I):relaxedRhs (I:=I) r (some i)=r:=rfl

/-- A finite real LP with an attained optimum has a dual multiplier
certificate, even with arbitrary degeneracy. Derived here from the verified
relaxed tangent alternative, not an imported LP-duality axiom. -/
theorem dual_witness_from_optimum (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x:E)
    (hx:feasible A b x)(hopt:∀z:E,feasible A b z→c z≤c x):
    ∃dualW:Y I,(∀i,0≤dualW i) ∧ (∀d:E,c d=∑i,dualW i*A d i) ∧
      c x=∑i,dualW i*b i:=by
  classical
  obtain ⟨r,hr,ht⟩:=infeasible_relaxed_tangent A b c x hx hopt
  have hinf:¬∃d:E,∀j:Option I,tangentForm A b c x d j≤relaxedRhs r j:=by
    rintro ⟨d,hd⟩
    have hsome(i:I):activeMap A b x d i≤r:=hd (some i)
    have hlt:=ht d hsome
    have hnone: -c d≤ -1:=hd none
    linarith
  obtain ⟨w,hwnn,hwp,hwzero,hwR⟩:=weak_affine_farkas (tangentForm A b c x) (relaxedRhs r) hinf
  have hbound:r*(∑ i : I,w (some i))≤w none:=by
    rw [Fintype.sum_option] at hwR
    simp only [relaxedRhs_none,relaxedRhs_some,mul_neg,mul_one] at hwR
    rw [←Finset.sum_mul] at hwR
    linarith
  have hwp0:0<w none:=by
    by_contra! hneg
    have h0:w none=0:=le_antisymm hneg (hwnn none)
    rw [h0] at hbound
    have hsum:0≤∑ i : I,w (some i):=Finset.sum_nonneg fun i _=>hwnn _
    have hsum0:∑ i : I,w (some i)=0:=by
      by_contra hn
      have hpos:0<∑ i : I,w (some i):=lt_of_le_of_ne hsum (fun he=>hn he.symm)
      nlinarith [mul_pos hr hpos]
    have hsome0(i:I):w (some i)=0:=by
      have hle:w (some i)≤∑ j : I,w (some j):=
        Finset.single_le_sum (fun j _=>hwnn (some j)) (mem_univ i)
      rw [hsum0] at hle
      exact le_antisymm hle (hwnn _)
    obtain ⟨j,hj⟩:=hwp
    cases j with
    | none => linarith
    | some i => linarith [hsome0 i]
  let dualW:Y I:=fun i=>if i∈active A b x then w (some i)/w none else 0
  have hdualW(i:I):0≤dualW i:=by
    unfold dualW
    split
    · exact div_nonneg (hwnn _) hwp0.le
    · norm_num
  have hd(d:E):c d=∑i,dualW i*A d i:=by
    have hsum:∑ i : I,w (some i)*activeMap A b x d i=w none*c d:=by
      have hh:=hwzero d
      rw [Fintype.sum_option] at hh
      simp only [tangentForm_none,tangentForm_some,mul_neg] at hh
      linarith
    have hrewrite:∑i,dualW i*A d i=(∑i,w (some i)*activeMap A b x d i)/w none:=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi:i∈active A b x
      · simp [dualW,hi,activeMap_coord]
        ring
      · simp [dualW,hi,activeMap_coord]
    rw [hrewrite,hsum]
    field_simp
  have hgap:defect A b dualW x=0:=by
    unfold defect
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:i∈active A b x
    · have hs:slack A b x i=0:=(Finset.mem_filter.mp hi).2
      rw [hs,mul_zero]
    · simp [dualW,hi]
  refine ⟨dualW,hdualW,hd,?_⟩
  rw [objective_defect A b dualW c hd x] at hgap
  linarith

/-- Kernel-complete original deterministic extension, from an attained
primal optimum alone; no explicitly assumed strong-dual multiplier. -/
theorem extended_delta_from_attained_optimum (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(xstar:E)
    (hx:feasible A b xstar)(hopt:∀z:E,feasible A b z→c z≤c xstar):
    0<extendedDelta A b c (c xstar) ∧ extendedDelta A b c (c xstar)≤1 ∧
    ∀x:E,feasible A b x→c xstar-c x<extendedDelta A b c (c xstar)→
      feasible A b (actualChoice A b c x)∧c (actualChoice A b c x)=c xstar:=by
  obtain ⟨dualW,hnn,hd,hval⟩:=dual_witness_from_optimum A b c xstar hx hopt
  rw [hval]
  exact extended_delta_correct A b dualW c hnn hd

#print axioms dual_witness_from_optimum
#print axioms extended_delta_from_attained_optimum
end
end ISMPDegenerateRound
