import scripts.DefectActualSignedStableProduct
/-! On every joint weak limit, the whole Gaussian label block is independent
of *both* the anchored window state and the extra bounded graph phase
coordinates, on the actual retained-count stratum. The limit itself is not
assumed to be Gaussian or to have any independence property. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External
open scoped Topology BigOperators Classical BoundedContinuousFunction
open Vu.DefectActualSignedStableProduct
namespace Vu.DefectActualSignedWindowLimit
set_option maxHeartbeats 1800000
def sel {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω](D:RegularSpectralData d N Ω)(m n:ℕ)(σ R:ℝ)(ω:Ω):Fin m→Fin (N n):=
 D.paddedWindowSelection n ω 0 σ (-R) R (fun _=>D.bulkPaddingIndex 0 m n)
def chi (m:ℕ):Base m →ᵇ ℝ:=(countStratumIndicator m).compContinuous ⟨Prod.fst,continuous_fst⟩
theorem actual {d m:ℕ}(hd:3≤d)(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (R:ℝ)(leaf:Fin d)(J:ℕ→UniformEnsemble d N→ℂ × ℂ)(hJ:∀n,Measurable (J n))(r:ℕ→ℕ)(hr:StrictMono r)
 (ρ:Measure (Obs m))[IsFiniteMeasure ρ]:
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let σ:=Vu.DefectActualMicroscopicTransfer.densityZero d
 let μ:=fun n=>law D P n σ R (J n) (sel D m n σ R)
 WeakLawConverges (μ ∘ r) ρ →
  ρ.restrict (Prod.fst ⁻¹' {x:Base m|x.1.2.1=m})=((ρ.map Prod.fst).restrict {x:Base m|x.1.2.1=m}).prod (finiteMarkLaw 0 m):=by
 intro D P σ μ hjoint
 letI:PolishSpace AnchoredCountingState:=isClosed_validAnchoredCountingState.polishSpace
 letI:MetricSpace AnchoredCountingState:=TopologicalSpace.metrizableSpaceMetric AnchoredCountingState
 have hfirst:=weakLaw_map (μ ∘ r) ρ hjoint Prod.fst continuous_fst
 let A:=fun n=>sel D m n σ R
 have ha(n i):Measurable (fun ω=>A n ω i):=
   D.measurable_paddedWindowSelection n 0 σ (-R) R (fun _=>D.bulkPaddingIndex 0 m n) (fun i=>D.measurable_bulkPaddingIndex 0 m n i) i
 let q:=fun n=>key (m:=m) D n σ R (J n)
 have hq(n):Measurable (q n):=mkey D n σ R (J n) (hJ n)
 have hf (G:Base m →ᵇ ℝ)(F:Labels m →ᵇ ℝ):
   Tendsto (fun n=>(∫z,G z.1*chi m z.1*F z.2 ∂(μ (r n)))-(∫x,G x*chi m x ∂(μ (r n)).map Prod.fst)*(∫x,F x ∂finiteMarkLaw 0 m)) atTop (𝓝 0):=by
   let H:=fun n ω=>(G (q n ω):ℂ)
   have hH(n):Measurable (H n):=(G.continuous.measurable.comp (hq n)).complex_ofReal
   have hC(n ω):‖H n ω‖≤‖G‖:=by simpa only [H,Complex.norm_real] using G.norm_coe_le_norm (q n ω)
   have h:=arbitrary hd hm N hn hi R leaf F H hH ‖G‖ hC
   have hlocal:Tendsto (fun n=>(∫ ω,D.windowCountWeight n 0 σ R m (H n) ω*((∫x,F x ∂D.twoEdgeLaw n ω (A n ω) leaf:ℝ):ℂ) ∂P)-(∫ ω,D.windowCountWeight n 0 σ R m (H n) ω ∂P)*((∫x,F x ∂finiteMarkLaw 0 m:ℝ):ℂ)) atTop (𝓝 0):=h
   have h':=Complex.continuous_re.continuousAt.tendsto.comp (hlocal.comp hr.tendsto_atTop)
   have he(n ω):D.windowCountWeight n 0 σ R m (H n) ω=((G (q n ω)*chi m (q n ω):ℝ):ℂ):=by
     change (if D.windowEigenCount n ω 0 σ (-R) R=m then _ else 0)=((G (q n ω)*(if D.windowEigenCount n ω 0 σ (-R) R=m then 1 else 0):ℝ):ℂ)
     split_ifs <;> simp [H]
   have hrw(n):(∫z,G z.1*chi m z.1*F z.2 ∂(μ n))=∫ω,G (q n ω)*chi m (q n ω)*(∫x,F x ∂D.twoEdgeLaw n ω (A n ω) leaf) ∂P:=
     tensor D P (by omega) n σ R (J n) (hJ n) (A n) (ha n) leaf (G*chi m) F
   have hs(n):(∫x,G x*chi m x ∂(μ n).map Prod.fst)=∫ω,G (q n ω)*chi m (q n ω) ∂P:=by
     rw [show (μ n).map Prod.fst=P.map (q n) from first D P (by omega) n σ R (J n) (hJ n) (A n) (ha n)]
     exact integral_map (hq n).aemeasurable (G*chi m).continuous.measurable.aestronglyMeasurable
   simpa only [Function.comp_def,hrw,hs,he,←Complex.ofReal_mul,integral_complex_ofReal,←Complex.ofReal_sub,Complex.ofReal_re,Complex.zero_re] using h'
 have h:=weakLimit_restrict_eq_prod_of_tensor_factorization (μ ∘ r) ρ (ρ.map Prod.fst) (finiteMarkLaw 0 m) (chi m) (fun x=>countStratumIndicator_zero_or_one m x.1) hjoint hfirst hf
 have he:{x:Base m|chi m x=1}={x|x.1.2.1=m}:=by
   ext x;change (if x.1.2.1=m then (1:ℝ) else 0)=1 ↔ x.1.2.1=m;by_cases hx:x.1.2.1=m <;> simp [hx]
 simpa only [he] using h
#print axioms actual
end Vu.DefectActualSignedWindowLimit
