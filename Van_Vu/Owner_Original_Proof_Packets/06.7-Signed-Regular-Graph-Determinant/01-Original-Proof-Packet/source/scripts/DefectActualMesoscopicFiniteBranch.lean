import scripts.DefectActualMesoscopicZeroBranch
import scripts.DefectActualMesoscopicTestBranch
/-! Quantitative physical finite-N determinant branch stability. No
assumptions on closeness of the unknown trace to its limiting value.
Only the removable test's +1 branch is needed. -/
noncomputable section
open scoped Classical
open Vu.DefectActualMesoscopicCompression Vu.DefectActualWeightedCross
open Vu.DefectActualMicroscopicTransfer Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualMesoscopicZeroBranch Vu.DefectActualMesoscopicRemovableTest
namespace Vu.DefectActualMesoscopicFiniteBranch
theorem perturb {N d:ℕ}(hN:0<N)(hd:3≤d){η:ℝ}(hη:0≤η)(hη₁:η≤1)(w:ℂ):
 ‖D N d η w-zeroD d w‖≤28*(η+1/(N:ℝ))*(1+‖w‖)^2:=by
 let E:=η+1/(N:ℝ);let X:ℝ:=1+‖w‖
 have hn:1≤(N:ℝ):=by exact_mod_cast hN
 have hε:0≤E:=by dsimp [E];positivity
 have he₂:E≤2:=by have h:1/(N:ℝ)≤1:=(div_le_one (Nat.cast_pos.mpr hN)).mpr hn;dsimp [E];linarith only [h,hη₁]
 have hX:1≤X:=by dsimp [X];linarith only [norm_nonneg w]
 have hX₀:0≤X:=zero_le_one.trans hX
 have hD:3≤(d:ℝ):=by exact_mod_cast hd
 have hD₁:1≤(d:ℝ):=by linarith only [hD]
 have hDc:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
 have ha:‖(a d:ℂ)‖≤1:=by
   rw [Complex.norm_real,Real.norm_eq_abs,abs_le];unfold a;constructor
   · have h:(2:ℝ)/(d:ℝ)≤2:= (div_le_iff₀ (by linarith only [hD])).2 (by linarith only [hD])
     linarith only [h]
   · have h:0≤(2:ℝ)/(d:ℝ):=by positivity
     linarith only [h]
 have hR:=Rcap (N:=N) η (show 1≤d by omega)
 have hA:‖A N d η w-(a d:ℂ)‖≤2*E*X:=by
   have eq:A N d η w-(a d:ℂ)= -2*((η:ℂ)*Complex.I*w)/(d:ℂ)+2*R0 (N:=N) (d:=d) η:=by
     unfold A a;push_cast;field_simp [hDc];ring
   rw [eq];apply (norm_add_le _ _).trans
   simp only [norm_div,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hη,Complex.norm_I,mul_one,Complex.norm_natCast]
   have hdiv:2*(η*‖w‖)/(d:ℝ)≤2*(η*‖w‖):=(div_le_self (by positivity) hD₁)
   dsimp [E,X];nlinarith only [hdiv,hR,hη,div_nonneg (by norm_num:0≤(1:ℝ)) (Nat.cast_nonneg N),mul_nonneg (div_nonneg (by norm_num:0≤(1:ℝ)) (Nat.cast_nonneg N)) (norm_nonneg w)]
 have hJ:‖J N d η w-2*w‖≤2*E:=by
   have eq:J N d η w-2*w= -2*R0 (N:=N) (d:=d) η:=by unfold J;ring
   rw [eq,norm_mul,norm_neg,Complex.norm_ofNat];dsimp [E];linarith only [hR,hη]
 have hA₂:‖A N d η w+(a d:ℂ)‖≤6*X:=by
   have eq:A N d η w+(a d:ℂ)=(A N d η w-(a d:ℂ))+2*(a d:ℂ):=by ring
   rw [eq];apply (norm_add_le _ _).trans;rw [norm_mul,Complex.norm_ofNat]
   nlinarith only [hA,ha,mul_nonneg (sub_nonneg.mpr he₂) hX₀,hX]
 have hJ₂:‖J N d η w+2*w‖≤8*X:=by
   have eq:J N d η w+2*w=(J N d η w-2*w)+4*w:=by ring
   rw [eq];apply (norm_add_le _ _).trans;rw [norm_mul,Complex.norm_ofNat]
   dsimp [X] at *;linarith only [hJ,he₂,norm_nonneg w]
 have eq:D N d η w-zeroD d w=(A N d η w-(a d:ℂ))*(A N d η w+(a d:ℂ))-(J N d η w-2*w)*(J N d η w+2*w):=by unfold D zeroD detₛ;ring
 rw [eq];apply (norm_sub_le _ _).trans;simp only [norm_mul]
 have h1:=mul_le_mul hA hA₂ (norm_nonneg _) (by positivity:0≤2*E*X)
 have h2:=mul_le_mul hJ hJ₂ (norm_nonneg _) (by positivity:0≤2*E)
 change _≤28*E*X^2
 nlinarith only [h1,h2,mul_nonneg (mul_nonneg hε hX₀) (sub_nonneg.mpr hX)]
theorem actual {N d:ℕ}(hN:0<N)(hd:3≤d){η:ℝ}(hη:0≤η)(hη₁:η≤1)(w:ℂ)(hw:0≤w.im)(hB:‖D N d η w-1‖≤1/9):
 4*densityZero d*‖w-(densityZero d:ℂ)*Complex.I‖≤
 2*‖g (D N d η w)‖+28*(η+1/(N:ℝ))*(1+‖w‖)^2:=by
 have h:=global d hd w hw
 have he:zeroD d w-1=(D N d η w-1)-(D N d η w-zeroD d w):=by ring
 rw [he] at h;exact h.trans ((norm_sub_le _ _).trans (add_le_add (Vu.DefectActualMesoscopicTestBranch.local_inverse _ hB) (perturb hN hd hη hη₁ w)))
#print axioms perturb
#print axioms actual
end Vu.DefectActualMesoscopicFiniteBranch
