import scripts.DefectActualFourSupportContraction
import scripts.DefectActualRealCovarianceProjection
/-! A complex weight is retained throughout both physical real moments.
The four support matrix contraction is an exact identity, not a real
part interchanged with a complex-weighted expectation. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualClippedChartGuards Vu.DefectActualFourSupportContraction
namespace Vu.DefectActualWeightedQuadraticContraction
variable {A:Type*} [Fintype A]
def average (p:A→Prop) (F:A→ℂ):(A→ℂ)→ₗ[ℂ]ℂ where
  toFun f:=masked p (fun s=>F s*f s)
  map_add' f g:=by unfold masked;rw [←Finset.expect_add_distrib];apply Finset.expect_congr rfl;intro s _;by_cases h:p s <;> simp [h,mul_add]
  map_smul' r f:=by unfold masked;change _=r*_;rw [Finset.mul_expect];apply Finset.expect_congr rfl;intro s _;by_cases h:p s <;> simp [h,mul_left_comm]
def sum (f:J→A→ℂ):A→ℂ:=∑i:J,σ i • f i
theorem sq (p:A→Prop) (F:A→ℂ) (f:J→A→ℂ):
   average p F ((sum f)^2)=∑i:J,∑j:J,σ i*σ j*average p F (f i*f j):=by
  let L:=average p F
  have he:(sum f)^2=∑i:J,∑j:J,(σ i*σ j) • (f i*f j):=by
    funext s
    simp only [Pi.pow_apply,sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  rw [he];simp only [map_sum,map_smul,smul_eq_mul]
theorem mix (p:A→Prop) (F:A→ℂ) (f:J→A→ℂ):
  average p F (sum f*f 2)=∑i:J,σ i*average p F (f i*f 2):=by
  have he:sum f*f 2=∑i:J,σ i • (f i*f 2):=by
    funext s
    simp only [sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
  rw [he];simp only [map_sum,map_smul,smul_eq_mul]
theorem scale (p:A→Prop) (F:A→ℂ) (f:J→A→ℂ) (k n:ℂ):
   n*average p F (((2*k) • (sum f))^2)=4*k^2*∑i:J,∑j:J,σ i*σ j*(n*average p F (f i*f j)) ∧
   n*average p F (((2*k) • (sum f))*(k • (f 2)))=2*k^2*∑i:J,σ i*(n*average p F (f i*f 2)):=by
  have h₁:((2*k) • (sum f))^2=(4*k^2) • ((sum f)^2):=by funext s;simp only [Pi.smul_apply,Pi.pow_apply,smul_eq_mul];ring
  have h₂:((2*k) • (sum f))*(k • (f 2))=(2*k^2) • (sum f*f 2):=by funext s;simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul];ring
  constructor
  · rw [h₁,map_smul,smul_eq_mul,sq,show n*(4*k^2*(∑i:J,∑j:J,σ i*σ j*(average p F) (f i*f j)))=4*k^2*(n*(∑i:J,∑j:J,σ i*σ j*(average p F) (f i*f j))) by ring]
    simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  · rw [h₂,map_smul,smul_eq_mul,mix,show n*(2*k^2*(∑i:J,σ i*(average p F) (f i*f 2)))=2*k^2*(n*(∑i:J,σ i*(average p F) (f i*f 2))) by ring]
    simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
#print axioms average
#print axioms sq
#print axioms mix
#print axioms scale
end Vu.DefectActualWeightedQuadraticContraction
