import scripts.DefectActualHolomorphicLogCost
import scripts.DefectActualPhysicalMomentContraction
/-! No pole occurs in the holomorphic square in the logarithm itself.
The proof uses actual complex deleted entries, not the real-variance
identity (which has a nonzero pole). -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualNativeMomentWindow Vu.DefectActualDeletedPairComparison
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectActualChosenCovariance
 Vu.DefectActualRealPhysicalCovariance Vu.DefectActualFourSupportContraction Vu.DefectActualContractedSwitchCovariance
 Vu.DefectActualHolomorphicLogCost Vu.DefectKestenMcKayCavityGlue Vu.DefectActualCompressedCoordinates
namespace Vu.DefectActualHolomorphicLogContraction
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def zc (η:ℝ) (i:J) (s:Proposal N d):ℂ:=z η (first i) (last i) s
theorem coord (η:ℝ):w (N:=N) (d:=d) η=(2*κ d η) • Vu.DefectActualWeightedQuadraticContraction.sum (zc η):=by
  funext s;unfold w;rw [(Vu.DefectActualPhysicalMomentContraction.coeff d η).1];change _=(2*κ d η)*(Vu.DefectActualWeightedQuadraticContraction.sum (zc η) s)
  congr 1
  change zc η 0 s+zc η 1 s-zc η 2 s-zc η 3 s=_
  simp only [Vu.DefectActualWeightedQuadraticContraction.sum,Fin.sum_univ_succ,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  change _=1*zc η 0 s+(1*zc η 1 s+((-1)*zc η 2 s+((-1)*zc η 3 s+0)));ring
def marked (q:Proposal N d→Prop) (η c:ℝ):(Proposal N d→ℂ)→ₗ[ℂ]ℂ:=Vu.DefectActualWeightedQuadraticContraction.average (guard q) (fun s=>phase c (centeredX η (graphOf s)))
def A (q:Proposal N d→Prop)(η c:ℝ)(i j:J):ℂ:=(N:ℂ)*marked q η c (zc η i*zc η j)
theorem chart (R:ℕ)(η γ β c:ℝ)(hd:3≤d)(i j:J):
 let p:=spec N d β η hd;let q:=admiss R (radius d γ η) p
 Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η c hd false (first i) (last i) (first j) (last j)=A q η c i j:=by
 intro p q
 have h:Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η c hd false (first i) (last i) (first j) (last j)=A q η c i j-target R η c p false (first i) (last i) (first j) (last j):=rfl
 rw [h,zero,sub_zero]
theorem scale (q:Proposal N d→Prop)(η c:ℝ):
 (N:ℂ)*marked q η c ((w η)^2)=4*(κ d η)^2*(∑i:J,∑j:J,σ i*σ j*A q η c i j):=by
 rw [coord]
 exact (Vu.DefectActualWeightedQuadraticContraction.scale (guard q) (fun s=>phase c (centeredX η (graphOf s))) (zc η) (κ d η) (N:ℂ)).1
theorem zero_contraction (a:J→J→ℂ) (M:ℝ)(hm:∀i j,‖a i j‖≤M)(k:ℂ)(hk:‖k‖≤1):
 ‖4*k^2*∑i:J,∑j:J,σ i*σ j*a i j‖≤64*M:=by
 have hh(i j:J):‖a i j-(if i=j then (0:ℂ) else 0)‖≤M:=by simpa only [ite_self,sub_zero] using hm i j
 have hz:‖∑i:J,∑j:J,σ i*σ j*a i j‖≤16*M:=by simpa only [mul_zero,sub_zero] using (quadratic a 0 M hh).1
 have hkk:‖k‖^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hk 2
 rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
 nlinarith only [mul_le_mul (show 4*‖k‖^2≤4 by linarith only [hkk]) hz (norm_nonneg _) (by norm_num:0≤(4:ℝ))]
theorem four (q:Proposal N d→Prop)(η c M:ℝ)(h:∀i j:J,‖A q η c i j‖≤M):
 ‖(N:ℂ)*marked q η c ((w η)^2)‖≤64*M:=
 (congrArg (fun x:ℂ=>‖x‖≤64*M) (scale q η c)).mpr
   (zero_contraction (A q η c) M h (κ d η) (positive d η).2)
theorem finite (R:ℕ)(η γ β c M:ℝ)(hd:3≤d)
 (h:∀i j k t:Fin 4,i≠j→k≠t→ ‖Vu.DefectActualCovarianceNativeWindow.diff N d R γ β η c hd false i j k t‖≤M):
 ‖(N:ℂ)*marked (admiss R (radius d γ η) (spec N d β η hd)) η c ((w η)^2)‖≤64*M:=
 four (N:=N) (d:=d) (admiss R (radius d γ η) (spec N d β η hd)) η c M (fun i j=>
   (congrArg (fun z:ℂ=>‖z‖≤M) (chart (N:=N) R η γ β c hd i j)).mp
     (h (first i) (last i) (first j) (last j) (supports.1 i) (supports.1 j)))
#print axioms coord
#print axioms chart
#print axioms scale
#print axioms zero_contraction
#print axioms four
#print axioms finite
end Vu.DefectActualHolomorphicLogContraction
