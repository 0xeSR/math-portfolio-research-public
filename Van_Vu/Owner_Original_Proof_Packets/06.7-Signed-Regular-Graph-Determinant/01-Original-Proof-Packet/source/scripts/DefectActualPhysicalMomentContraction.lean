import scripts.DefectActualContractedSwitchCovariance
import scripts.DefectActualWeightedQuadraticContraction
import scripts.DefectActualSwitchPairProductCosts
/-! The contracted covariance is the weighted expectation of the
actual *physical* first-order determinant and old-numerator responses. -/
noncomputable section
open LocalLaw
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualClippedChartGuards Vu.DefectActualOrdinaryRejection
 Vu.DefectActualLocalStarScale Vu.DefectActualNativeMomentWindow Vu.DefectActualDeletedPairComparison
 Vu.DefectReversiblePhaseStationarity Vu.DefectActualSwitchTransportODE Vu.DefectActualRealPhysicalCovariance
 Vu.DefectActualFourSupportContraction Vu.DefectActualContractedSwitchCovariance Vu.DefectKestenMcKayCavityGlue
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualCompressedCoordinates Vu.DefectActualPhysicalLinearCoordinates
 Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualPhysicalMomentContraction
variable {N d:ℕ}
def coords (η:ℝ) (i:J) (s:Proposal N d):ℂ:=((z η (first i) (last i) s).re:ℂ)
def V (η:ℝ) (s:Proposal N d):ℂ:=((((2*((1-(g d η)^2)⁻¹))*Vu.DefectActualPhysicalLinearCoordinates.mix (cut s η)).re):ℂ)
def B (η:ℝ) (s:Proposal N d):ℂ:=(((((1-(g d η)^2)⁻¹)*(cut s η Vu.DefectActualPhysicalLinearCoordinates.a Vu.DefectActualPhysicalLinearCoordinates.b)).re):ℂ)
theorem coeff (d:ℕ)(η:ℝ):(1-(g d η)^2)⁻¹=κ d η ∧ κ d η=(((1+(cavityU d η)^2)⁻¹:ℝ):ℂ):=by
  constructor
  · unfold κ g;rw [mul_pow,Complex.I_sq];congr 1;ring
  · push_cast;rfl
theorem coordinates (η:ℝ):V (N:=N) (d:=d) η=(2*κ d η) • (Vu.DefectActualWeightedQuadraticContraction.sum (coords η)) ∧
   B (N:=N) (d:=d) η=κ d η • (coords η 2):=by
  obtain ⟨h,h'⟩:=coeff d η;unfold V B;rw [h,h']
  constructor
  · funext s
    change (((2*((((1+(cavityU d η)^2)⁻¹:ℝ):ℂ)))*Vu.DefectActualPhysicalLinearCoordinates.mix (cut s η)).re:ℂ)=_
    rw [show (2:ℂ)*((((1+(cavityU d η)^2)⁻¹:ℝ):ℂ))=((2*(1+(cavityU d η)^2)⁻¹:ℝ):ℂ) by push_cast;rfl,Complex.re_ofReal_mul,Complex.ofReal_mul]
    simp only [Vu.DefectActualWeightedQuadraticContraction.sum,Fin.sum_univ_succ,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have he:((Vu.DefectActualPhysicalLinearCoordinates.mix (cut s η)).re:ℂ)=coords η 0 s+coords η 1 s-coords η 2 s-coords η 3 s:=by
      unfold Vu.DefectActualPhysicalLinearCoordinates.mix;rw [Complex.sub_re,Complex.sub_re,Complex.add_re];push_cast;rfl
    rw [he];change _=2*_*(1*coords η 0 s+(1*coords η 1 s+((-1)*coords η 2 s+((-1)*coords η 3 s+0))));ring
  · funext s
    rw [Complex.re_ofReal_mul,Complex.ofReal_mul];rfl
theorem identities (q:Proposal N d→Prop) (η c:ℝ):
  let p:=guard q;let F:=fun s:Proposal N d=>phase c (centeredX η (graphOf s));let A:=fun i j:J=>(N:ℂ)*raw η c q i j;let k:=κ d η
  (N:ℂ)*masked p (fun s=>F s*(V η s)^2)=4*k^2*(∑i:J,∑j:J,σ i*σ j*A i j) ∧
  (N:ℂ)*masked p (fun s=>F s*(V η s*B η s))=2*k^2*(∑i:J,σ i*A i 2):=by
  intro p F A k
  obtain ⟨hv,hb⟩:=coordinates (N:=N) (d:=d) η
  have ht:=Vu.DefectActualWeightedQuadraticContraction.scale p F (coords η) k (N:ℂ)
  rw [←hv,←hb] at ht
  have hw(i j:J):Vu.DefectActualWeightedQuadraticContraction.average p F (coords η i*coords η j)=raw η c q i j:=by
    unfold raw Vu.DefectActualRealCovarianceProjection.rcov Vu.DefectActualWeightedQuadraticContraction.average
    change masked p _=masked p _;congr 1;funext s;exact (mul_assoc (F s) (coords η i s) (coords η j s)).symm
  simp_rw [hw] at ht;exact ht
#print axioms coeff
#print axioms coordinates
#print axioms identities
end Vu.DefectActualPhysicalMomentContraction
