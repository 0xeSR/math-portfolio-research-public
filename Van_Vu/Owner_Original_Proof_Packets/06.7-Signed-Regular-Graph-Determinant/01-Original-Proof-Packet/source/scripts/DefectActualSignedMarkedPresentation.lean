import scripts.DefectActualSignedAnchoredSine
import scripts.DefectActualSignedWindowField
noncomputable section
open MeasureTheory BourgadeHuang Filter Set
open scoped Topology ENNReal BigOperators
namespace GeneralizedBulk.External.RegularSpectralData
open Graph GeneralizedBulk.Counting GeneralizedBulk.Analysis GeneralizedBulk.Gaussian
open GeneralizedBulk.Exterior GeneralizedBulk.KestenMcKay GeneralizedBulk.Entropy.ChannelRates
variable {d : ℕ} {N : ℕ → ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable (D : RegularSpectralData d N Ω)
set_option maxHeartbeats 5000000 in
theorem phase_mark_geometry_HY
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
    (∀q:ℕ,Integrable (fun s:AnchoredCountingState=>‖s.val.2‖^q) ν) ∧ (∀ᵐ s ∂ν,anchoredLinearCoefficient s=0) ∧ (∀ᵐ s ∂ν,s.val.1.measure Set.univ=∞) := by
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
  exact ⟨fun q=>hmoms.1.norm_pow q,hmoms.2.1,hmass⟩

end GeneralizedBulk.External.RegularSpectralData
namespace Vu.DefectActualSignedMarkedPresentation
open GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.External GeneralizedBulk.Entropy.ChannelRates
set_option maxHeartbeats 2200000
theorem scalarGeometry (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (r:ℕ→ℕ)(hr:StrictMono r)(ν:Measure AnchoredCountingState)[IsProbabilityMeasure ν]:
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let hE:=Vu.DefectActualSignedFieldTruncation.centralBulk d hd
 let p:=Parameters.regular d 0 (by exact_mod_cast hd) hE
 WeakLawConverges (fun n=>P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale p.center)) ν→
 (∀q:ℕ,Integrable (fun s:AnchoredCountingState=>‖s.val.2‖^q) ν) ∧ (∀ᵐ s ∂ν,anchoredLinearCoefficient s=0) ∧ (∀ᵐ s ∂ν,s.val.1.measure Set.univ=∞):=by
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
 exact D.phase_mark_geometry_HY P hu hd HC K hK hbulk c hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 HL HM hα₁ hχ 0 hE (Set.mem_univ _) gap hgap hwindow L hL (D.provedHYGeometryInput P hu hd) r hr ν hw

open GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.Analysis MeasureTheory Set
open Vu.DefectActualSignedStratumConvergence Vu.DefectActualSignedWindowField
abbrev Core:={z:C.B|massClass z.1=none}
theorem measurableCore:MeasurableSet {z:C.B|massClass z.1=none}:=(measurable_massClass.comp measurable_fst) (measurableSet_singleton none)
def X (x:Core):PresentedState ℕ:=stratumPresentation none ⟨x.val.1,x.property⟩
def J (x:Core):ℂ × ℂ:=x.val.2
theorem mX:Measurable X:=(measurable_stratumPresentation none).comp ((measurable_fst.comp measurable_subtype_coe).subtype_mk)
theorem mJ:Measurable J:=measurable_snd.comp measurable_subtype_coe
@[simp] theorem scalar(x:Core):(X x).scalar=x.val.1:=stratumPresentation_scalar none _
def coreLaw(ρ:Measure C.B):Measure Core:=ρ.comap Subtype.val
theorem push(ρ:Measure C.B)(hρ:∀ᵐ x ∂ρ,massClass x.1=none):(coreLaw ρ).map (fun s=>((X s).scalar,J s))=ρ:=by
 have eq:(fun s:Core=>((X s).scalar,J s))=Subtype.val:=by funext s;exact Prod.ext (scalar _) rfl
 rw [eq,coreLaw,map_comap_subtype_coe measurableCore];exact Measure.restrict_eq_self_of_ae_mem hρ
theorem prob(ρ:Measure C.B)[IsProbabilityMeasure ρ](hρ:∀ᵐ x ∂ρ,massClass x.1=none):IsProbabilityMeasure (coreLaw ρ):=by
 have h:=congrArg (fun μ:Measure C.B=>μ univ) (push ρ hρ)
 have hf:Measurable (fun s:Core=>((X s).scalar,J s)):=(PresentedState.measurable_scalar.comp mX).prodMk mJ
 change ((coreLaw ρ).map (fun s=>((X s).scalar,J s))) univ=ρ univ at h
 rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ (μ:=ρ)] at h
 exact ⟨h⟩
theorem actual (d:ℕ)(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (r:ℕ→ℕ)(hr:StrictMono r)(M:ℕ→UniformEnsemble d N→ℂ × ℂ)(hM:∀n,Measurable (M n))(ρ:Measure C.B)[IsProbabilityMeasure ρ]:
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let p:=p0 d hd
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,M (r n) ω))) ρ→
 IsProbabilityMeasure (coreLaw ρ) ∧ (coreLaw ρ).map (fun s=>((X s).scalar,J s))=ρ ∧
 (coreLaw ρ).map (fun s=>(X s).scalar)=phaseSineAnchor ∧
 (∀q:ℕ,Integrable (fun s=>‖(X s).scalar.val.2‖^q) (coreLaw ρ)) ∧ (∀ᵐ s ∂coreLaw ρ,anchoredLinearCoefficient (X s).scalar=0):=by
 intro D P p hw
 let ν:=ρ.map Prod.fst
 letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map measurable_fst.aemeasurable
 have hc:p.center=0:=by simp [p,p0,Parameters.regular_center]
 have hscalar:WeakLawConverges (fun n=>P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale p.center)) ν:=by
   rw [hc];have h:=weakLaw_map _ _ hw Prod.fst continuous_fst
   have he(n):(P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,M (r n) ω))).map Prod.fst=P.map (fun ω=>D.microscopicCountingState (r n) ω 0 p.scale 0):=by
     have hg:Measurable (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,M (r n) ω)):=(D.measurable_microscopicCountingState _ _ _ _).prodMk (hM (r n))
     rw [Measure.map_map measurable_fst hg];rfl
   simpa only [he] using h
 obtain ⟨hm,hl,hmass⟩:=scalarGeometry d hd N hn hi r hr ν hscalar
 have hSine:=Vu.DefectActualSignedAnchoredSine.actual d hd N hn hi r hr ν hscalar
 have hgood:∀ᵐ s ∂ν,massClass s=none:=hmass.mono (fun s hs=>(massClass_eq_none_iff s).mpr hs)
 have hρ:∀ᵐ x ∂ρ,massClass x.1=none:=ae_of_ae_map (p:=fun s:AnchoredCountingState=>massClass s=none) measurable_fst.aemeasurable hgood
 have hpush:=push ρ hρ
 have f:Measurable (fun s:Core=>((X s).scalar,J s)):=(PresentedState.measurable_scalar.comp mX).prodMk mJ
 have hs:(coreLaw ρ).map (fun s=>(X s).scalar)=ν:=by
   have he:=congrArg (Measure.map Prod.fst) hpush
   rw [Measure.map_map measurable_fst f] at he;exact he
 have hf:Measurable (fun s:Core=>(X s).scalar):=PresentedState.measurable_scalar.comp mX
 refine ⟨prob ρ hρ,hpush,hs.trans hSine,?_,?_⟩
 · intro q;have h:=hm q;rw [←hs] at h;exact h.comp_measurable hf
 · rw [←hs] at hl;exact ae_of_ae_map (p:=fun s:AnchoredCountingState=>anchoredLinearCoefficient s=0) hf.aemeasurable hl
#print axioms actual
end Vu.DefectActualSignedMarkedPresentation
