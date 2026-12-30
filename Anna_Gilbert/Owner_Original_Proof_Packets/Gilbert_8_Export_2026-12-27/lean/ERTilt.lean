import ERBits
/-! Chernoff bound for any adaptively selected free pool. -/
namespace Gilbert.ERTilt
open Gilbert.ERLaw Gilbert.ERBits Finset Real
open scoped Classical
variable {n : ℕ}

def successes (b : SampleSpace n) (S : Finset (Pair n)) := S.filter (fun i => b i = true)

lemma formula (lam s : ℝ) (A : Pool n) (b : SampleSpace n) :
    product lam s A univ b = weight lam b *
      ((exp s)^(successes b (A b)).card / mgf (prob lam n) s ^ (A b).card) := by
  unfold product term
  rw [prod_mul_distrib]
  apply congrArg (fun r => weight lam b * r)
  simp only [mem_univ,true_and,← prod_filter,filter_mem_eq_inter,univ_inter]
  unfold tilt
  rw [prod_div_distrib,prod_const,← prod_filter,prod_const]
  rfl

lemma lower (lam s : ℝ) (A : Pool n) (b : SampleSpace n) :
    weight lam b * exp (((successes b (A b)).card:ℝ)*s -
      (A b).card*(prob lam n*(exp s-1))) ≤ product lam s A univ b := by
  rw [formula,exp_sub,exp_nat_mul,exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (ERLaw.nn lam b)
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos (positive lam s) _)
  apply pow_le_pow_left₀ (positive lam s).le
  rw [mgf,add_comm]
  exact add_one_le_exp _

noncomputable def risk (lam : ℝ) (F : SampleSpace n → Prop) :=
  ∑ b ∈ univ.filter F, weight lam b

theorem tail (lam s t : ℝ) (A : Pool n) (h : Free A) (F : SampleSpace n → Prop)
    (big : ∀ b, F b → t ≤ ((successes b (A b)).card:ℝ)*s -
      (A b).card*(prob lam n*(exp s-1))) : risk lam F ≤ exp (-t) := by
  have nn (b : SampleSpace n) : 0 ≤ product lam s A univ b :=
    (mul_nonneg (ERLaw.nn lam b) (exp_pos _).le).trans (lower lam s A b)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos t),risk,sum_mul]
  calc
    _ ≤ ∑ b ∈ univ.filter F, product lam s A univ b := by
      apply sum_le_sum
      intro b m
      exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (big _ (mem_filter.mp m).2))
        (ERLaw.nn lam b)).trans (lower lam s A b)
    _ ≤ ∑ b, product lam s A univ b :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => nn b
    _ = 1 := mass lam s A h univ

end Gilbert.ERTilt
#print axioms Gilbert.ERTilt.tail
