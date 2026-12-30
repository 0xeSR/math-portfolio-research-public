import scripts.DefectSignedMarkedWindowKernel
import GeneralizedBulk.Graph.WindowField
/-! Literal identity for actual graph samples: on each count stratum the
covariance-centered physical matrix with both graph marks is exactly the
common polynomial of the ordered eigenvalue and Gaussian-label test. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open Vu.DefectSignedMarkedWindowKernel
open scoped Topology BigOperators Classical
namespace Vu.DefectSignedMarkedWindowSource
variable {d m:ℕ}{N:ℕ→ℕ}{Ω V:Type*}[MeasurableSpace Ω][Fintype V](D:RegularSpectralData d N Ω)
def sample(n:ℕ)(p:Parameters)(R:ℝ)(J:Ω→ℂ × ℂ)(w:V→GraphNonreal)(z:Ω × ProposalSample (N n) d):C.B × (V→EndpointMatrix):=
 ((D.microscopicCountingState n z.1 0 p.scale 0,J z.1),fun v=>D.microscopicWindowMatrix n 0 p R (w v) z)
omit [Fintype V] in
theorem msample(n:ℕ)(p:Parameters)(R:ℝ)(J:Ω→ℂ × ℂ)(hJ:Measurable J)(w:V→GraphNonreal):Measurable (sample D n p R J w):=
 (((D.measurable_microscopicCountingState n 0 p.scale 0).prodMk hJ).comp measurable_fst).prodMk (measurable_pi_lambda _ (fun v=>D.measurable_microscopicWindowMatrix n 0 p R (w v)))
omit [Fintype V] in
theorem mcount(R:ℝ):Measurable (fun z:C.B × (V→EndpointMatrix)=>intervalCount z.1.1.val.1 (-R) R):=
 (((measurable_intervalCount (-R) R).comp (measurable_fst.comp measurable_subtype_coe)).comp measurable_fst).comp measurable_fst
set_option maxHeartbeats 1500000
theorem source (P:Measure Ω)(n:ℕ)(p:Parameters)(R:ℝ)(J:Ω→ℂ × ℂ)(hJ:Measurable J)(w:V→GraphNonreal)(m:ℕ):
 let a:=Vu.DefectActualSignedWindowLimit.sel D m n p.scale R
 let A:Set (C.WinBase m):={x|x.1.2.1=m}
 ((P.prod (uniformOrientedProposals (N n) d)).map (sample D n p R J w)).restrict {z|intervalCount z.1.1.val.1 (-R) R=m}=
 ((Vu.DefectActualSignedStableProduct.law D P n p.scale R J a).restrict (Prod.fst ⁻¹' A)).map (poly p (fun v=>((w v).val,false))):=by
 intro a A
 have ha(i):Measurable (fun ω=>a ω i):=D.measurable_paddedWindowSelection n 0 p.scale (-R) R (fun _=>D.bulkPaddingIndex 0 m n) (fun i=>D.measurable_bulkPaddingIndex 0 m n i) i
 have hG:=Vu.DefectActualSignedStableProduct.sample_meas D n p.scale R J hJ a ha
 have hA:MeasurableSet (Prod.fst ⁻¹' A:Set (C.O m)):=(measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))) (measurableSet_singleton m)
 have hD:MeasurableSet {z:C.B × (V→EndpointMatrix)|intervalCount z.1.1.val.1 (-R) R=m}:=(mcount R) (measurableSet_singleton m)
 rw [Measure.restrict_map (msample D n p R J hJ w) hD,Vu.DefectActualSignedStableProduct.law,Measure.restrict_map hG hA,Measure.map_map (cpoly p _).measurable hG]
 apply Measure.map_congr
 have hm:MeasurableSet {z:Ω × ProposalSample (N n) d|D.windowEigenCount n z.1 0 p.scale (-R) R=m}:=((D.measurable_windowEigenCount n 0 p.scale (-R) R).comp measurable_fst) (measurableSet_singleton m)
 change _=ᵐ[(P.prod (uniformOrientedProposals (N n) d)).restrict {z|D.windowEigenCount n z.1 0 p.scale (-R) R=m}] _
 filter_upwards [ae_restrict_mem hm] with z hz
 refine Prod.ext (by rfl) ?_
 exact congrArg (fun a:WindowFieldState V=>a.2) (D.microscopicWindowState_eq_polynomial_of_count n 0 0 p R w (fun _=>D.bulkPaddingIndex 0 m n) z hz)
#print axioms source
end Vu.DefectSignedMarkedWindowSource
