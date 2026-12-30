import scripts.DefectSignedMarkedWindowSource
import scripts.DefectActualSignedZeroStratum
import GeneralizedBulk.Analysis.CountableRestrictionConvergence
/-! Stable convergence of the literal finite spectral-window matrix at every
requested spectral point, retaining the ancillary graph marks and the scalar
anchor, to the canonical iid Gaussian extension of any presentation of their
joint base limit. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedStratumConvergence
open Vu.DefectSignedMarkedWindowKernel Vu.DefectSignedMarkedWindowSource
open scoped Topology BigOperators Classical
namespace Vu.DefectActualSignedWindowField
set_option maxHeartbeats 1700000
def p0(d:ℕ)(hd:3≤d):Parameters:=Parameters.regular d 0 (by exact_mod_cast hd) (Vu.DefectActualSignedFieldTruncation.centralBulk d hd)
theorem scale(d:ℕ)(hd:3≤d):(p0 d hd).scale=Vu.DefectActualMicroscopicTransfer.densityZero d:=by
 have h0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
 simp only [p0,Parameters.regular_scale,Vu.DefectActualMicroscopicTransfer.densityZero,zero_pow (by decide:2≠0),sub_zero,Real.sqrt_mul (by norm_num:0≤(4:ℝ))]
 rw [show Real.sqrt (4:ℝ)=2 by norm_num];field_simp [h0.ne'];ring
variable {S I V:Type*}[MeasurableSpace S][Countable I][Fintype V]
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))(K:ℝ)(hK:∀n x,‖J n x‖≤K)
 (r:ℕ→ℕ)(hr:StrictMono r)(R:ℝ)(leaf:Fin d)(w:V→GraphNonreal)
 (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(Jlim:S→ℂ × ℂ)(hJlim:Measurable Jlim):
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let B:=fun s:S=>((X s).scalar,Jlim s)
 let ρ:=π.map B
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω))) ρ →
 (∀ᵐ x ∂ρ,x.1.val.1.measure {-R}=0 ∧ x.1.val.1.measure {R}=0) →
 WeakLawConverges (fun n=>(P.prod (uniformOrientedProposals (N (r n)) d)).map (sample D (r n) p R (J (r n)) w))
   ((π.prod (iidLaw (markLaw p.p) I)).map (fun z=>(B z.1,field X p R (fun v=>((w v).val,false)) z))):=by
 intro p D P B ρ hbase hbd
 let μ:=fun n=>(P.prod (uniformOrientedProposals (N (r n)) d)).map (sample D (r n) p R (J (r n)) w)
 let ξ:Measure (C.B × (V→EndpointMatrix)):=(π.prod (iidLaw (markLaw p.p) I)).map (fun z=>(B z.1,field X p R (fun v=>((w v).val,false)) z))
 let count:=fun z:C.B × (V→EndpointMatrix)=>intervalCount z.1.1.val.1 (-R) R
 have hc:Measurable count:=mcount R
 have hB:Measurable B:=(PresentedState.measurable_scalar.comp hX).prodMk hJlim
 letI:IsProbabilityMeasure ρ:=isProbabilityMeasure_map hB.aemeasurable
 letI:∀n,IsProbabilityMeasure (uniformOrientedProposals (N (r n)) d):=fun n=>uniformOrientedProposals_isProbability _ _ (hn _) (by omega)
 letI:∀n,IsProbabilityMeasure (μ n):=fun n=>isProbabilityMeasure_map (msample D _ p R _ (hJ _) w).aemeasurable
 have hF:Measurable (field X p R (fun v=>((w v).val,false))):=measurable_pi_lambda _ (fun v=>measurable_globalWindowField X hX p R _)
 letI:IsProbabilityMeasure ξ:=isProbabilityMeasure_map ((hB.comp measurable_fst).prodMk hF).aemeasurable
 apply weakLaw_of_countable_restrictions μ ξ (fun _=>count) count (fun _=>hc) hc
 intro m
 let a:=fun n=>Vu.DefectActualSignedWindowLimit.sel D m n p.scale R
 let A:Set (C.WinBase m):={x|x.1.2.1=m}
 have hsc:p.scale=Vu.DefectActualMicroscopicTransfer.densityZero d:=scale _ _
 have hp:p.p=0:=by simp [p,p0,Parameters.regular_p]
 have hb':WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 (Vu.DefectActualMicroscopicTransfer.densityZero d) 0,J (r n) ω))) ρ:=by simpa only [hsc] using hbase
 have hmark:WeakLawConverges (fun n=>(Vu.DefectActualSignedStableProduct.law D P (r n) p.scale R (J (r n)) (a (r n))).restrict (Prod.fst ⁻¹' A))
  (((ρ.map (win m R)).restrict A).prod (finiteMarkLaw p.p m)):=by
   cases m with
   | zero => simpa only [a,hsc,hp,A] using Vu.DefectActualSignedZeroStratum.actual hd N hn hi J hJ r R ρ hb' hbd
   | succ m => simpa only [a,hsc,hp,A] using Vu.DefectActualSignedStratumConvergence.actual hd (Nat.succ_pos m) N hn hi J hJ K hK r hr R leaf ρ hb' hbd
 have hw:=weakLaw_map _ _ hmark (poly p (fun v=>((w v).val,false))) (cpoly p _)
 have hl(n):(μ n).restrict {z|count z=m}=_:=source D P (r n) p R (J (r n)) (hJ _) w m
 have ht:ξ.restrict {z|count z=m}=_:=target π X hX Jlim hJlim p R (fun v=>((w v).val,false)) m
 simpa only [hl,ht] using hw
#print axioms actual
end Vu.DefectActualSignedWindowField
