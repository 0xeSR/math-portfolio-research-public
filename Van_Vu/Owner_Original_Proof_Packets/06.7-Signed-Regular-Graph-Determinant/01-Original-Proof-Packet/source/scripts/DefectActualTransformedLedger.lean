import scripts.DefectActualRawCovarianceLedger
import scripts.DefectActualCrossProductBudget
/-! The true linear cross entries after deletion have exactly one
conjugated singular component (identical ordered bit support), and all
sixteen holomorphic covariance entries are controlled by the actual
normalized differentiated trace. No independence of entries is used. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments Vu.DefectActualConditionalSwitchDrift
 Vu.DefectActualTransformedCovariance Vu.DefectActualRawCovarianceLedger Vu.DefectActualWeightedCross
namespace Vu.DefectActualTransformedLedger
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable {N d:ℕ}
theorem unorm (t:ℝ) (ht:|t|≤1) (i j:Bool):‖U t i j‖≤1:=by
  unfold U;split
  · simp
  · simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using ht
def ol (G:Graph N d) (η t:ℝ) (i i' j j':Bool):ℂ:=
    𝔼 e:Edge G,𝔼 f:Edge G,transformed G η t i j e f*transformed G η t i' j' e f
def sl (G:Graph N d) (η t:ℝ) (i i' j j':Bool):ℂ:=
    𝔼 e:Edge G,𝔼 f:Edge G,transformed G η t i j e f*star (transformed G η t i' j' e f)
theorem holo_form (G:Graph N d) (η t:ℝ) (i i' j j':Bool):
   (N:ℂ)*ol G η t i i' j j'=∑a:Bool,∑b:Bool,∑c:Bool,∑k:Bool,
       (U t i a*U t j b)*(U t i' c*U t j' k)*((N:ℂ)*hol G η a c b k):=by
  have hprod(e f:Edge G):transformed G η t i j e f*transformed G η t i' j' e f=
    ∑a:Bool,∑b:Bool,∑c:Bool,∑k:Bool,(U t i a*U t j b)*(U t i' c*U t j' k)*(C G η a b e f*C G η c k e f):=by
    unfold transformed;simp only [Fintype.sum_bool];ring
  unfold ol;simp_rw [hprod];simp only [Finset.expect_sum_comm,←Finset.mul_expect,Finset.mul_sum,hol,mul_left_comm (N:ℂ)]
theorem bounds (G:Graph N d) (η t:ℝ) (hN:0<N) (hd:0<d) (hη:0<η) (h1:η≤1) (ht:|t|≤1) (i i' j j':Bool):
    ‖(N:ℂ)*ol G η t i i' j j'‖≤48*stat G η ∧
    ‖(N:ℂ)*sl G η t i i' j j'-(1+(t:ℂ)^2)^2*lead G η i i' j j'‖≤4*(1+‖signal G η‖):=by
  have hu (a b c k:Bool):‖(U t i a*U t j b)*(U t i' c*U t j' k)‖≤1:=by
    simp only [norm_mul]
    have hq (w x y z:Bool):‖U t w x‖*‖U t y z‖≤1:=by simpa only [one_mul] using mul_le_mul (unorm t ht w x) (unorm t ht y z) (norm_nonneg _) zero_le_one
    simpa only [one_mul] using mul_le_mul (hq i a j b) (hq i' c j' k) (by positivity) zero_le_one
  have hc:‖(1+(t:ℂ)^2)^2‖≤4:=by
    have hpow:‖(t:ℂ)^2‖≤1:=by rw [norm_pow];apply pow_le_one₀ (norm_nonneg _);simpa using ht
    have hplus:=norm_add_le (1:ℂ) ((t:ℂ)^2);rw [norm_one] at hplus
    rw [norm_pow];exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hplus,hpow] : ‖1+(t:ℂ)^2‖≤2) 2).trans_eq (by norm_num)
  constructor
  · rw [holo_form];apply (norm_sum_le ..).trans
    calc
      _≤∑_a:Bool,∑_b:Bool,∑_c:Bool,∑_k:Bool,3*stat G η:=by
        apply Finset.sum_le_sum;intro a _;apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro b _
        apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro c _
        apply (norm_sum_le ..).trans;apply Finset.sum_le_sum;intro k _
        rw [norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) (hu a b c k)).trans
        exact (norm_bounds G η hN hd hη h1 a c b k).1
      _=48*stat G η:=by simp only [Fintype.sum_bool];ring
  · rw [sl,actual_transformed_covariance G η t hη hd]
    change ‖(N:ℂ)*((1+(t:ℂ)^2)^2*ses G η i i' j j')-(1+(t:ℂ)^2)^2*lead G η i i' j j'‖≤_
    rw [mul_left_comm,←mul_sub,norm_mul];exact mul_le_mul hc (norm_bounds G η hN hd hη h1 i i' j j').2 (norm_nonneg _) (by norm_num)
#print axioms holo_form
#print axioms bounds
end Vu.DefectActualTransformedLedger
