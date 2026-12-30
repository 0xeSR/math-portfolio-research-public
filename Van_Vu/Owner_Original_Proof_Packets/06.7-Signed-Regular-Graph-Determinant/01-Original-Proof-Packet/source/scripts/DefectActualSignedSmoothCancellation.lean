import scripts.DefectActualSignedMarkedPresentation
import scripts.DefectActualSignedBaseSubsequence
import scripts.DefectActualSignedRotationLaw
import scripts.DefectSignedMarkedCancellation
import scripts.DefectCanonicalSourceSpectrum
/-! Subsequence principle for the true finite uniform graph, including its
actual smoothed determinant phase and magnitude Fourier weight. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedWindowField Vu.DefectActualSignedBaseSubsequence Vu.DefectActualSignedPhysicalTags
open scoped Topology Classical BigOperators
namespace Vu.DefectActualSignedSmoothCancellation
namespace C
export Vu.DefectActualSignedMarkedPresentation (coreLaw X J mX mJ)
end C
theorem actual (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hN:∀n,1<N n)(hi:Tendsto N atTop atTop)[hG:∀n,Nonempty (RegularGraph (N n) d)]
 (u Y:ℝ)(hY:0<Y):
 Tendsto (fun n=>∫g,Vu.DefectActualSignedVerticalBoundary.smoothPhase g Y*Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphEndpoint.realNormalized (N n) d g) ∂Vu.DefectUniformGraphEndpoint.regularGraphLaw (N n) d) atTop (𝓝 0):=by
 let hn:=fun n=>Nat.zero_lt_one.trans (hN n)
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let a:=vertical Y hY
 let T:=fun n=>tags (hn n) hd u a
 let M:=fun n ω=>T n (D.spectralRegularGraph n ω)
 let obs:=fun n ω=>(D.microscopicCountingState n ω 0 p.scale 0,M n ω)
 have mM(n):Measurable (M n):=(measurable_of_finite (T n)).comp (D.measurable_spectralRegularGraph n)
 have bM(n ω):‖M n ω‖≤1:=bound _ _ _ _ _
 have mo(n):Measurable (obs n):=(D.measurable_microscopicCountingState n 0 p.scale 0).prodMk (mM n)
 let E:=fun n=>∫ω,val (obs n ω) ∂P
 have hE(n):E n=∫g,Vu.DefectActualSignedVerticalBoundary.smoothPhase g Y*Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphEndpoint.realNormalized (N n) d g) ∂Vu.DefectUniformGraphEndpoint.regularGraphLaw (N n) d:=by
   let f:=fun g:RegularGraph (N n) d=>Vu.DefectActualSignedVerticalBoundary.smoothPhase g Y*Vu.DefectLevyBridge.phase u (Vu.DefectUniformGraphEndpoint.realNormalized (N n) d g)
   have haE:E n=∫ω,f (D.spectralRegularGraph n ω) ∂P:=by
     apply integral_congr_ae;apply Eventually.of_forall;intro ω
     change (tags (hn n) hd u (vertical Y hY) (D.spectralRegularGraph n ω)).1*_=_;rw [vertical_eq];rfl
   have hP:P.map (D.spectralRegularGraph n)=GeneralizedBulk.Graph.regularGraphLaw (N n) d:=canonicalSpectralData_uniform d N hn hi n
   have hmap: (∫g,f g ∂P.map (D.spectralRegularGraph n))=∫ω,f (D.spectralRegularGraph n ω) ∂P:=
     integral_map (D.measurable_spectralRegularGraph n).aemeasurable (measurable_of_finite f).aestronglyMeasurable
   rw [hP] at hmap
   exact haE.trans hmap.symm
 suffices tend:Tendsto E atTop (𝓝 0) by exact tend.congr hE
 apply tendsto_of_subseq_tendsto;intro r hr
 obtain ⟨k,hk,hrk⟩:=strictMono_subseq_of_tendsto_atTop hr
 obtain ⟨ν,t,ht,hw⟩:=Vu.DefectActualSignedBaseSubsequence.actual hd N hn hi M mM bM (r ∘ k)
 let R:=r ∘ k ∘ t
 have hR:StrictMono R:=hrk.comp ht
 have base:WeakLawConverges (fun n=>P.map (obs (R n))) ν:=hw
 obtain ⟨hs,hlim⟩:=support (fun _=>P) (fun n=>obs (R n)) (fun n=>mo _) (fun n ω=>prod_bound _ (bM (R n) ω)) ν base
 obtain ⟨hπ,hpair,hS,hall,hlin⟩:=Vu.DefectActualSignedMarkedPresentation.actual d hd N hn hi R hR M mM ν base
 let π:=C.coreLaw ν
 letI:IsProbabilityMeasure π:=hπ
 have hB:Measurable (fun s=>( (C.X s).scalar,C.J s)):=(PresentedState.measurable_scalar.comp C.mX).prodMk C.mJ
 have hc:∀ᵐ x ∂π,‖(C.J x).1*(C.J x).2‖≤1:=by
   rw [←hpair] at hs
   exact (ae_map_iff hB.aemeasurable (measurableSet_le cval.norm.measurable measurable_const)).mp hs
 have hm:Integrable (fun s=>‖(C.X s).scalar.val.2‖) π:=by simpa only [pow_one] using hall 1
 have hrot:=Vu.DefectActualSignedRotationLaw.actual hd N hN hi u a R hR ⟨0,by omega⟩ π C.X C.mX hm C.J C.mJ hlin (by rw [hpair];exact base)
 have hz:=Vu.DefectSignedMarkedCancellation.zero π C.X C.mX hm p hall hS C.J C.mJ hc Y hY hlin hrot
 have hv:(∫x,val x ∂(ν:Measure Base))=0:=by
   rw [←hpair,integral_map hB.aemeasurable cval.measurable.aestronglyMeasurable];exact hz
 rw [hv] at hlim
 exact ⟨k ∘ t,hlim⟩
#print axioms actual
end Vu.DefectActualSignedSmoothCancellation
