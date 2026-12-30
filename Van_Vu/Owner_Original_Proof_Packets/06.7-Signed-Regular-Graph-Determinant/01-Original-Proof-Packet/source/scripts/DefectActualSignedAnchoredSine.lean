import GeneralizedBulk.ProvedRegularGraphUniversality
import scripts.DefectActualSignedFieldTruncation
/-! Expose the full *anchored* Sine-one law (poles AND resolvent anchor) in
the actual uniform graph model. The pinned identification proof constructs
this stronger hierarchy already; its public endpoint projects to poles.
This copy of the relevant proof steps changes only that final projection. -/
noncomputable section
open MeasureTheory BourgadeHuang Filter Set
open scoped Topology ENNReal BigOperators
namespace GeneralizedBulk
abbrev phaseSineAnchor:Measure AnchoredCountingState:=RationalBulk.sineBetaAnchoredLaw (1:ℚ) (by norm_num)
theorem phase_exact_product
    (parameters : Parameters)
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (P : Measure S) [IsProbabilityMeasure P]
    (Q : Measure T) [IsProbabilityMeasure Q]
    (X : S → AnchoredCountingState) (hX : Measurable X)
    (hm : ∀ q : ℕ, Integrable (fun x => ‖(X x).val.2‖ ^ q) P)
    (h dh ds : ℂ → S → T → ℂ)
    (response : Loop.ProductResponseIdentities P Q X
      (parameters.contractionCoefficient : ℂ) h dh ds) :
    Measure.map X P = phaseSineAnchor := by
  have hκ : (parameters.contractionCoefficient : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt parameters.contractionCoefficient_pos
  exact congrArg (fun μ:ProbabilityMeasure AnchoredCountingState=>(μ:Measure AnchoredCountingState)) (RationalBulk.bourgade_huang_theorem_1_5_anchored (1:ℚ) (by norm_num) P X (by simpa using response.bulkLoopEquations hκ hX hm))

theorem phase_exact_wick
    (parameters : Parameters)
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (P : Measure S) [IsProbabilityMeasure P]
    (Q : Measure T) [IsProbabilityMeasure Q]
    (X : S → AnchoredCountingState) (hX : Measurable X)
    (hm : ∀ q : ℕ, Integrable (fun x => ‖(X x).val.2‖ ^ q) P)
    (kernel : S → Marked.SpectralSlot → Marked.SpectralSlot → ℂ)
    (Z : S → Marked.SpectralSlot → T → EndpointMatrix)
    (wick : Marked.WickFiberData P Q parameters X kernel Z)
    (flow : Marked.StationaryWeightedResponse P Q parameters X Z) :
    Measure.map X P = phaseSineAnchor := by
  exact phase_exact_product parameters P Q X hX hm _ _ _
    (Marked.productResponseIdentities P Q parameters X kernel Z wick flow)

open Gaussian Exterior
variable {I S : Type*} [Countable I] [MeasurableSpace S]
variable (P : Measure S) [IsProbabilityMeasure P]
variable (X : S → PresentedState I) (hX : Measurable X)
variable (hm1 : Integrable (fun x => ‖(X x).scalar.val.2‖) P)
theorem phase_exact_jet [Infinite I] (parameters : Parameters)
    (hm : ∀ q : ℕ, Integrable (fun x => ‖(X x).scalar.val.2‖ ^ q) P)
    (hlinear : ∀ᵐ x ∂P, anchoredLinearCoefficient (X x).scalar = 0)
    (hswitch : Measure.map (action GeneralizedSwitching.endpointPermutation)
      (Measure.map (gaussianExteriorJet P X hX hm1 parameters)
        (P.prod (iidLaw (markLaw parameters.p) I))) =
      Measure.map (gaussianExteriorJet P X hX hm1 parameters)
        (P.prod (iidLaw (markLaw parameters.p) I))) :
    Measure.map (fun x => (X x).scalar) P = phaseSineAnchor := by
  exact phase_exact_wick parameters P (iidLaw (markLaw parameters.p) I)
    (fun x => (X x).scalar) (PresentedState.measurable_scalar.comp hX) hm
    (fun x => particleKernel (X x).scalar) (constructedZ P X hX hm1 parameters)
    (constructedZ_wickFiberData P X hX hm1 parameters hlinear)
    (constructed_stationaryWeightedResponse P X hX hm1 parameters hm hlinear hswitch)

/-- The generalized marked switching criterion with the actual Gaussian
series and exterior flow fully constructed. The single symmetry assumption is
the joint law of `(tau,K)`; derivative-jet symmetry is derived measurably. -/
theorem phase_exact_exterior [Infinite I] (parameters : Parameters)
    (hm : ∀ q : ℕ, Integrable (fun x => ‖(X x).scalar.val.2‖ ^ q) P)
    (hlinear : ∀ᵐ x ∂P, anchoredLinearCoefficient (X x).scalar = 0)
    (hswitch : Measure.map (action GeneralizedSwitching.endpointPermutation)
      (Measure.map (gaussianExterior P X hX hm1 parameters)
        (P.prod (iidLaw (markLaw parameters.p) I))) =
      Measure.map (gaussianExterior P X hX hm1 parameters)
        (P.prod (iidLaw (markLaw parameters.p) I))) :
    Measure.map (fun x => (X x).scalar) P = phaseSineAnchor := by
  apply phase_exact_jet P X hX hm1 parameters hm hlinear
  exact constructedJet_symmetry_of_value_law P X hX hm1 parameters hlinear
    GeneralizedSwitching.endpointPermutation hswitch

end GeneralizedBulk
namespace GeneralizedBulk.Exterior
open Gaussian Counting Analysis
variable (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
variable (hm1 : Integrable (fun s : AnchoredCountingState => ‖s.val.2‖) ν)
theorem phase_exact_mass
    (parameters : Parameters)
    (hm : ∀ q : ℕ, Integrable (fun s : AnchoredCountingState => ‖s.val.2‖ ^ q) ν)
    (hlinear : ∀ᵐ s ∂ν, anchoredLinearCoefficient s = 0)
    (hmass : ∀ᵐ s ∂ν, s.val.1.measure Set.univ = ∞)
    (hswitch : Measure.map (action GeneralizedSwitching.endpointPermutation)
      (Measure.map (massExterior ν hm1 parameters) (massMarkedLaw ν parameters)) =
      Measure.map (massExterior ν hm1 parameters) (massMarkedLaw ν parameters)) :
    ν=phaseSineAnchor := by
  let P := (infiniteBranchLaw ν hmass : Measure (MassState none))
  have hmap : Measure.map (Subtype.val : MassState none → AnchoredCountingState) P = ν :=
    infinite_branch_scalar_marginal ν hmass
  have hmp (q : ℕ) : Integrable
      (fun s : MassState none => ‖(stratumPresentation none s).scalar.val.2‖ ^ q) P := by
    have hi := hm q
    rw [← hmap] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp hi
  have hlp : ∀ᵐ s ∂P, anchoredLinearCoefficient (stratumPresentation none s).scalar = 0 := by
    rw [← hmap] at hlinear
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hlinear
  have hs := hswitch
  rw [massExterior_law_eq_infinite_branch ν hm1 hmass parameters] at hs
  letI : Infinite (MassLabels none) := inferInstanceAs (Infinite ℕ)
  have hid := phase_exact_exterior P
    (stratumPresentation none) (measurable_stratumPresentation none)
    (massStratum_anchor_integrable ν hm1 (infiniteActive ν hmass)) parameters hmp hlp hs
  exact hmap.symm.trans hid
end GeneralizedBulk.Exterior
namespace GeneralizedBulk.External.RegularSpectralData
open Graph GeneralizedBulk.Counting GeneralizedBulk.Analysis GeneralizedBulk.Gaussian
open GeneralizedBulk.Exterior GeneralizedBulk.KestenMcKay GeneralizedBulk.Entropy.ChannelRates
variable {d : ℕ} {N : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable (D : RegularSpectralData d N Ω)
set_option maxHeartbeats 5000000 in
theorem phase_anchor_limit_HY
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hUniform : ∀ n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) d)
    (hd : 3 ≤ d) (HC : HYCoarseInput D P (D.kestenMcKayQuantile (by exact_mod_cast hd)))
    (K : Set ℝ) (hK : IsCompact K) (hbulk : ∀ E ∈ K,E^2 < 4*((d : ℝ)-1))
    (c0 : ℝ) (hc1 : c0 < channelNoiseExponent (channelTheta 1 d))
    (hc2 : c0 < channelNoiseExponent (channelTheta 2 d))
    (hcr : c0 < HC.rigidity_exponent) (hcs : c0 ≤ 1/16)
    (HL : HYLocalStarInput D P K c0 (treeGreenStar d (by exact_mod_cast hd)))
    {Km : Set ℝ} {alpha : ℝ} (HM : HYMesoscopicInput D P Km alpha) (halpha : alpha < 1)
    (hchi : 2*alpha < proposalCovarianceExponent d HC.rigidity_exponent HL.local_exponent c0)
    (E : ℝ) (hEbulk : E^2 < 4*((d : ℝ)-1)) (hE : E ∈ Km)
    (gap : ℝ) (hgap : 0 < gap) (hwindow : Set.Icc (E-2*gap) (E+2*gap) ⊆ K)
    (L : ℕ) (hL : 2*gap ≤ (2 : ℝ)^L) (HG : HYGeometryInput D P)
    (r : ℕ → ℕ) (hr : StrictMono r)
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hscalar : let parameters := Parameters.regular d E (by exact_mod_cast hd) hEbulk
      External.WeakLawConverges
        (fun n => P.map (fun ω => D.microscopicCountingState (r n) ω E parameters.scale parameters.center)) ν) :
    ν=phaseSineAnchor := by
  let parameters := Parameters.regular d E (by exact_mod_cast hd) hEbulk
  letI : Nonempty Ω := ProbabilityMeasure.nonempty (⟨P,inferInstance⟩ : ProbabilityMeasure Ω)
  have hEabs : |E| < 2*Real.sqrt (d-1 : ℝ) := by
    have hdreal : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hnonneg : (0 : ℝ) ≤ (d : ℝ)-1 := by linarith
    apply (sq_lt_sq₀ (abs_nonneg E) (by positivity : (0 : ℝ) ≤ 2*Real.sqrt (d-1 : ℝ))).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hnonneg]
    norm_num
    exact hEbulk
  let KBS : Set ℝ := {E}
  have hEBS : E ∈ KBS := Set.mem_singleton E
  let BS := D.provedBSQualitativeInput P hUniform hd KBS isCompact_singleton (by
    intro x hx
    have hx' : x=E := Set.mem_singleton_iff.mp hx
    simpa only [hx'] using hEabs)
  have hscalar' : WeakLawConverges
      (fun n => P.map (fun ω => D.microscopicCountingState (r n) ω E parameters.scale parameters.center)) ν := hscalar
  have hmoms := D.HY_bulk_scalar_limit_moments hUniform hd HC K hK hbulk c0 hc1 hc2 hcr hcs
    HL HM hchi.le E hE gap hgap hwindow L hL parameters.scale parameters.center parameters.scale_pos r hr ν hscalar'
  have hm : Integrable (fun s : AnchoredCountingState => ‖s.val.2‖) ν := by
    simpa only [pow_one] using hmoms.1.norm_pow 1
  have hmass := (D.HY_bulk_scalar_limit_normalization P hUniform hd HC K hK hbulk c0 hc1 hc2 hcr hcs
    HL HM halpha hchi KBS BS E hEbulk hE hEBS gap hgap hwindow L hL HG r hr ν hscalar').2
  have hswitch : Measure.map (action GeneralizedSwitching.endpointPermutation)
      (Measure.map (massExterior ν hm parameters) (massMarkedLaw ν parameters)) =
      Measure.map (massExterior ν hm parameters) (massMarkedLaw ν parameters) := by
    apply D.massExterior_switching_of_rawJet_limits P hUniform (by omega) r hr ν hm parameters
      E parameters.center hmoms.2.1 hmass
    intro S
    exact D.rawValueJet_converges_of_BS_HY_limit P hUniform hd HC K hK hbulk c0 hc1 hc2 hcr hcs
      HL HM halpha hchi KBS BS E hEbulk hE hEBS gap hgap hwindow L hL HG r hr ν hm hscalar'
      (fun i : S => i.val)
  exact phase_exact_mass ν hm parameters
    (fun q => hmoms.1.norm_pow q) hmoms.2.1 hmass hswitch

end GeneralizedBulk.External.RegularSpectralData
namespace Vu.DefectActualSignedAnchoredSine
open GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.External GeneralizedBulk.Entropy.ChannelRates
set_option maxHeartbeats 2200000
theorem actual (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (r:ℕ→ℕ)(hr:StrictMono r)(ν:Measure AnchoredCountingState)[IsProbabilityMeasure ν]:
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let hE:=Vu.DefectActualSignedFieldTruncation.centralBulk d hd
 let p:=Parameters.regular d 0 (by exact_mod_cast hd) hE
 WeakLawConverges (fun n=>P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale p.center)) ν→
 ν=phaseSineAnchor:=by
 intro D P hE p hw
 have hu:=canonicalSpectralData_uniform d N hn hi
 let HC:=D.provedHYCoarseInput P hu hd
 obtain ⟨K,gap,L,hK,_,hgap,hbulk,hwindow,hL⟩:=exists_compact_bulk_window d 0 hE
 let c:=entropyHeight 2 d HC.rigidity_exponent
 have hc:=canonical_entropy_height_bounds d HC.rigidity_exponent HC.rigidity_exponent_pos
 change 0<c ∧ c<channelNoiseExponent (channelTheta 1 d) ∧ c<channelNoiseExponent (channelTheta 2 d) ∧ c<HC.rigidity_exponent ∧ c≤1/16 at hc
 let HL:=D.provedHYLocalStarInput P hu hd K c hc.1 (by linarith [hc.2.2.2.2])
 obtain ⟨alpha,hα,hα₁,hχ⟩:=exists_strict_mesoscopic_exponent d HC.rigidity_exponent HL.local_exponent c HL.local_exponent_pos HL.height_range.1 hc.2.2.2.1 (by linarith [HL.height_range.2])
 let HM:=D.provedHYMesoscopicInput P hu hd Set.univ alpha hα
 exact D.phase_anchor_limit_HY P hu hd HC K hK hbulk c hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 HL HM hα₁ hχ 0 hE (Set.mem_univ _) gap hgap hwindow L hL (D.provedHYGeometryInput P hu hd) r hr ν hw
#print axioms actual
end Vu.DefectActualSignedAnchoredSine
