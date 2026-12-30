import scripts.DefectActualMesoscopicLogDegree
import scripts.DefectActualMesoscopicGeometryGrowth
/-! The geometry rate issue is solved uniformly at M proportional to log
N, not by a fixed-degree diagonalization. -/
noncomputable section
open GeneralizedBulk.Graph
open Vu.DefectActualMesoscopicAllRadiusGeometry Vu.DefectActualMesoscopicGeometryGrowth
open Vu.DefectActualMesoscopicLogDegree
namespace Vu.DefectActualMesoscopicGrowingBudget
def deg(m:ℕ)(x:ℝ):ℕ:=degree (K m:ℝ) x
theorem actual(m:ℕ)(x:ℝ)(hx:1≤x):
 let k:ℝ:=K m;let M:=deg m x
 cost m (2*M+1)≤4*k^60*x^(1/5:ℝ) ∧ (regularBallBound (m+2) (2*M+1):ℝ)≤k^24*x^(2/25:ℝ):=by
 intro k M
 have hk:1<k:=by dsimp [k,K];push_cast;nlinarith only [(show (0:ℝ)≤(m:ℝ) by positivity),sq_nonneg (m:ℝ)]
 have hu:k^M≤x^(1/100:ℝ):=budget k x hk hx
 have h:=Vu.DefectActualMesoscopicGeometryGrowth.exp m (2*M+1)
 have ht:tBound (2*M+1)=M*4+12:=by unfold tBound;omega
 have he:((K m^tBound (2*M+1):ℕ):ℝ)=(k^M)^4*k^12:=by push_cast;rw [ht,pow_add,pow_mul]
 have h₁:=h.1;have h₂:(regularBallBound (m+2) (2*M+1):ℝ)≤((K m ^ tBound (2*M+1):ℕ):ℝ)^2:=by exact_mod_cast h.2
 rw [he] at h₁ h₂
 have h₅:(k^M)^20≤x^(1/5:ℝ):=by
   apply (pow_le_pow_left₀ (pow_nonneg ((zero_lt_one.trans hk).le) _) hu 20).trans_eq
   rw [←Real.rpow_mul_natCast (zero_le_one.trans hx)];norm_num
 have h₈:(k^M)^8≤x^(2/25:ℝ):=by
   apply (pow_le_pow_left₀ (pow_nonneg ((zero_lt_one.trans hk).le) _) hu 8).trans_eq
   rw [←Real.rpow_mul_natCast (zero_le_one.trans hx)];norm_num
 constructor
 · apply h₁.trans;calc
     _=4*k^60*(k^M)^20:=by ring
     _≤_:=mul_le_mul_of_nonneg_left h₅ (by positivity)
 · apply h₂.trans;calc
     _=k^24*(k^M)^8:=by ring
     _≤_:=mul_le_mul_of_nonneg_left h₈ (by positivity)
#print axioms actual
end Vu.DefectActualMesoscopicGrowingBudget
