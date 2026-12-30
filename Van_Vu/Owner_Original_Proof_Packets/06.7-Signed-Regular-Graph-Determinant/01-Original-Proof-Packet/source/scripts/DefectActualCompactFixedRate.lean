import scripts.DefectActualCompactFixedRadiusVariance
import scripts.DefectActualNativeSharpTrace
import scripts.DefectActualTreeUniformRate
/-! The giant literal old-edge source budget has a fixed-d scalar
majorant times (1/(N eta) + local bad + ordinary flux + star flux +
source failure). The constant does not depend on N, eta or marks. -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualNativeSharpTrace Vu.DefectActualNativeFirstVariance Vu.DefectActualPairedEntryCap
 Vu.DefectActualGraphFirstVariance Vu.DefectActualTreeCavityNormalization Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualFirstRootAverage Vu.DefectActualUniformStarScales Vu.DefectActualOldMarkedCavity
namespace Vu.DefectActualCompactFixedRate
def oldBudget (N d D R:ℕ) (γ η B:ℝ) (m h:ℂ) (E L κ δ F:ℝ):ℝ:=
      8192*(1+B)^2*(2*F*(weight d*2*((d:ℝ)^2*Vu.FixedCompactRadius.Vu.DefectActualNativeFirstVariance.root N d D R γ η B m h E L κ+
          (d:ℝ)^2*Vu.FixedCompactRadius.Vu.DefectActualNativeFirstVariance.own N d D R γ η B)+(1+(d:ℝ))^2*δ^2*Vu.FixedCompactRadius.Vu.DefectActualCommonStarScale.bad N d 1 γ η)+δ^2*(2/(N:ℝ)^D)+Vu.FixedCompactRadius.Vu.DefectActualNativeFirstVariance.own N d D R γ η B)+
      (B+1)^2*Vu.FixedCompactRadius.Vu.DefectActualCommonStarScale.bad N d 1 γ η
def exc (N d D R:ℕ) (γ η:ℝ):ℝ:=
  2*(2/(N:ℝ)^D)+2*Vu.FixedCompactRadius.Vu.DefectActualCommonStarScale.bad N d 1 γ η+
     Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)+Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True)
def Cs (d:ℕ) (H B:ℝ):ℝ:=
  |Vu.DefectActualUniformStarBudget.finalC d (Vu.DefectActualTreeUniformRate.cL d 1 H)
    (Vu.DefectActualTreeUniformRate.cK d 1 d H) B (Vu.DefectActualTreeUniformRate.cR d 1 H)
    (Vu.DefectActualTreeUniformRate.cM d 1 H) 0|+64*|Vu.DefectActualTreeUniformRate.cR d 1 H|
def Co (B:ℝ):ℝ:=64*(33:ℝ)^4*B+1024
def Cr (d:ℕ) (H B:ℝ):ℝ:=(d:ℝ)^2*(2*(Cs d H B+512*(Fintype.card (I d):ℝ)*Co B)+8*B+1)
def Cw (d:ℕ) (H B F:ℝ):ℝ:=8192*(1+B)^2*(2*F*(weight d*2*((d:ℝ)^2*Cr d H B+(d:ℝ)^2*Co B)+(1+(d:ℝ))^2)+1+Co B)+(B+1)^2
theorem budget (N d D R:ℕ) (γ η H B B₀ E F:ℝ) (hd:3≤d) (hη:0<η) (hh:η≤H) (hB:0≤B) (hbb:B≤B₀)
    (hE:0≤E) (hE₁:E≤1) (hF:0≤F) (hx:normalized N η≤1):
    let m:=center d η;let h:=g d η;let L:=loss_j 1 m E;let κ:=kappa d L;let δ:=16*E
    0≤L→L≤1→0≤κ→κ≤1→δ≤1→
    Vu.DefectActualCompactFixedRate.oldBudget N d D R γ η B m h E L κ δ F≤Cw d H B₀ F*(normalized N η+exc N d D R γ η):=by
  intro m h L κ δ hL hL₁ hκ hκ₁ hδ
  let x:=normalized N η;let S:=x+exc N d D R γ η
  let bad:=Vu.FixedCompactRadius.Vu.DefectActualCommonStarScale.bad N d 1 γ η
  let f:=Vu.DefectActualOrdinaryFluxLimit.flux N d R (fun _=>True)
  let j:=Vu.DefectActualBicyclicFluxLimit.flux N d 1 R (fun _=>True)
  let fail:=2/(N:ℝ)^D
  have hf:0≤f:=Vu.DefectActualOrdinaryFluxLimit.flux_nonneg _ _ _ _
  have hj:0≤j:=Vu.DefectActualBicyclicFluxLimit.flux_nonneg _ _ _ _ _
  have hf₀:0≤fail:=by dsimp [fail];positivity
  have hb:0≤bad:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
  have hB₀:0≤B₀:=hB.trans hbb
  have hx0:0≤x:=by dsimp [x,normalized];positivity
  have hseq:S=x+(2*fail+2*bad+f+j):=rfl
  have hxS:x≤S:=by rw [hseq];linarith
  have hbad:bad≤S:=by rw [hseq];linarith
  have hfail:fail≤S:=by rw [hseq];linarith
  have hs:0≤S:=hx0.trans hxS
  have h₀:2*fail+2*bad+f≤S:=by rw [hseq];linarith
  have h₁:2*fail+2*bad+j≤S:=by rw [hseq];linarith
  have hbx:B/((N:ℝ)*η)≤B₀*S:=by
    change B*((N:ℝ)*η)⁻¹≤_;exact mul_le_mul hbb hxS hx0 hB₀
  have hown:Vu.FixedCompactRadius.Vu.DefectActualNativeFirstVariance.own N d D R γ η B≤Co B₀*S:=by
    change 64*33^4*(B/((N:ℝ)*η))+1024*(2*fail+2*bad+f)≤_
    unfold Co;rw [add_mul,mul_assoc (64*(33:ℝ)^4)]
    exact add_le_add (mul_le_mul_of_nonneg_left hbx (by norm_num)) (mul_le_mul_of_nonneg_left h₀ (by norm_num))
  have hU:0≤Co B₀:=by unfold Co;positivity
  have ha:=Vu.DefectActualTreeUniformRate.tree_budget N d 1 d η H E B B₀ 0 0 0 hd hη hh hE hE₁ hB hbb le_rfl le_rfl le_rfl hx hL hL₁ hκ (by simp)
  let J:=Vu.DefectActualUniformStarBudget.finalC d (Vu.DefectActualTreeUniformRate.cL d 1 H)
    (Vu.DefectActualTreeUniformRate.cK d 1 d H) B₀ (Vu.DefectActualTreeUniformRate.cR d 1 H) (Vu.DefectActualTreeUniformRate.cM d 1 H) 0
  let Y:=Vu.DefectActualTreeUniformRate.cR d 1 H
  have hx₂:x^2≤S:=by nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx),hxS]
  have he₂:E^2≤1:=by nlinarith only [mul_nonneg hE (sub_nonneg.mpr hE₁),hE₁]
  have hκ₂:κ^2≤1:=by nlinarith only [mul_nonneg hκ (sub_nonneg.mpr hκ₁),hκ₁]
  have hδ₂:δ^2≤1:=by have hz:0≤δ:=mul_nonneg (by norm_num) hE;nlinarith only [mul_nonneg hz (sub_nonneg.mpr hδ),hδ]
  have hbudget:Vu.DefectActualScalarStarMean.budget N d 1 m h E η L κ B 0≤Cs d H B₀*S:=by
    dsimp only at ha;rw [add_zero] at ha
    apply ha.trans
    change J*E^2*x+64*Y*x^2≤(|J|+64*|Y|)*S
    rw [add_mul,mul_assoc J,mul_assoc (64:ℝ) Y,mul_assoc (64:ℝ) |Y|]
    exact add_le_add (mul_le_mul (le_abs_self _) ((mul_le_mul_of_nonneg_right he₂ hx0).trans (by simpa using hxS)) (by positivity) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) hx₂ (sq_nonneg _) (abs_nonneg _)) (by norm_num))
  have hu:|Vu.DefectUniformGraphEndpoint.cavityU d η|≤1:=by simpa [g,Complex.norm_real,Real.norm_eq_abs] using cavity_norm d η hd hη
  have hpow:(1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2≤4:=by
    have hh:=pow_le_pow_left₀ (abs_nonneg _) hu 2;rw [sq_abs] at hh
    nlinarith only [pow_le_pow_left₀ (by positivity : 0≤1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)
      (show 1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2≤2 by linarith only [hh]) 2]
  have hroot:Vu.FixedCompactRadius.Vu.DefectActualNativeFirstVariance.root N d D R γ η B m h E L κ≤Cr d H B₀*S:=by
    let c:ℝ:=Fintype.card (I d)
    have hco:512*c*κ^2≤512*c:=by simpa using mul_le_mul_of_nonneg_left hκ₂ (by dsimp [c];positivity : 0≤512*c)
    have hterm:512*c*κ^2*Vu.FixedCompactRadius.Vu.DefectActualNativeFirstVariance.own N d D R γ η B≤512*c*(Co B₀*S):=by
      exact (mul_le_mul_of_nonneg_left hown (by dsimp [c];positivity)).trans (mul_le_mul_of_nonneg_right hco (mul_nonneg hU hs))
    have hdg: (1+(Vu.DefectUniformGraphEndpoint.cavityU d η)^2)^2*(B/((N:ℝ)*η))≤4*(B₀*S):=
      mul_le_mul hpow hbx (div_nonneg hB (by positivity)) (by norm_num)
    unfold Vu.FixedCompactRadius.Vu.DefectActualNativeFirstVariance.root;change (d:ℝ)^2*(2*(_+(512*c*κ^2)*_)+2*_+(2*fail+2*bad+j))≤_
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hbudget hterm) (by norm_num : (0:ℝ)≤2)) (mul_le_mul_of_nonneg_left hdg (by norm_num : (0:ℝ)≤2))) h₁) (sq_nonneg _)).trans_eq (by unfold Cr;dsimp only [c];ring)
  have hhW:0≤weight d:=by unfold weight;positivity
  have hdg:δ^2*bad≤S:=(mul_le_mul hδ₂ hbad hb zero_le_one).trans_eq (one_mul _)
  have hfb:δ^2*fail≤S:=(mul_le_mul hδ₂ hfail hf₀ zero_le_one).trans_eq (one_mul _)
  have hmain:=add_le_add (mul_le_mul_of_nonneg_left hroot (sq_nonneg (d:ℝ))) (mul_le_mul_of_nonneg_left hown (sq_nonneg (d:ℝ)))
  have hlin:=mul_le_mul_of_nonneg_left hmain (mul_nonneg hhW (by norm_num : (0:ℝ)≤2))
  have hrest:=mul_le_mul_of_nonneg_left hdg (sq_nonneg (1+(d:ℝ)))
  have hsum:=add_le_add (mul_le_mul_of_nonneg_left (add_le_add hlin hrest) (mul_nonneg (by norm_num : (0:ℝ)≤2) hF)) hfb
  have hBsq:(1+B)^2≤(1+B₀)^2:=pow_le_pow_left₀ (by positivity) (add_le_add_left hbb 1) 2
  have hCs:0≤Cs d H B₀:=by unfold Cs;positivity
  have hCr:0≤Cr d H B₀:=by unfold Cr;positivity
  have htop:=mul_le_mul_of_nonneg_left (add_le_add hsum hown) (by linarith only [sq_nonneg (1+B)] : 0≤8192*(1+B)^2)
  unfold Vu.DefectActualCompactFixedRate.oldBudget Cw
  rw [mul_assoc ((1+(d:ℝ))^2) (δ^2)]
  change _+ (B+1)^2*bad≤_
  apply (add_le_add htop (mul_le_mul (by simpa only [add_comm B 1,add_comm B₀ 1] using hBsq) hbad hb (sq_nonneg (B₀+1)))).trans
  let A:=2*F*(weight d*2*((d:ℝ)^2*(Cr d H B₀*S)+(d:ℝ)^2*(Co B₀*S))+(1+(d:ℝ))^2*S)+S+Co B₀*S
  have hA:0≤A:=by dsimp only [A];positivity
  have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBsq (by norm_num : (0:ℝ)≤8192)) hA
  apply (add_le_add_right hh ((B₀+1)^2*S)).trans_eq
  change 8192*(1+B₀)^2*A+_ = _*S
  dsimp only [A];ring
#print axioms budget
end Vu.DefectActualCompactFixedRate
