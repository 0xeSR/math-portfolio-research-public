import scripts.DefectActualSignedSwitchWeakLimit
import scripts.DefectSignedTaggedExterior
noncomputable section
open MeasureTheory Filter Set GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis GeneralizedBulk.External GeneralizedBulk.Exterior
open Vu.DefectActualSignedSwitchWeakLimit Vu.DefectSignedTaggedExterior
open scoped Topology Classical
namespace Vu.DefectActualSignedSwitchInvariant
variable {E:Type*}[PseudoMetricSpace E][MeasurableSpace E][BorelSpace E][TopologicalSpace.SeparableSpace E]
theorem actual (N:ℕ→ℕ)(d:ℕ)(hd:3≤d)(hn:∀n,1<N n)(hi:Tendsto N atTop atTop)
 [hG:∀n,Nonempty (Vu.DefectUniformGraphEndpoint.RegularGraph (N n) d)]
 (u:ℝ)(w:ℕ→ℂ)(hw:∀n,(w n).im≠0)(e:GraphExteriorState→E)(c:E→E)(hc:Continuous c)
 (he:∀x,c (e x)=e (action GeneralizedSwitching.endpointPermutation x))
 (ν:Measure (Tag × E))[IsProbabilityMeasure ν]:
 let h:∀n,0<N n:=fun n=>Nat.zero_lt_one.trans (hn n)
 WeakLawConverges (fun n=>(edgePairLaw (N n) d).map (bundle (h n) hd u (w n) e)) ν→ν.map (keep c)=ν:=by
 intro h hs
 have ht:=Vu.DefectActualSignedSwitchWeakLimit.actual N d hd hn hi u w hw e ν hs
 have hc':Continuous (keep c):=continuous_fst.prodMk (hc.comp continuous_snd)
 apply weak_limit_marginal_eq _ _ hs _ hc' _ _
 have eq(n):(edgePairLaw (N n) d).map (changed (h n) hd u (w n) e)=((edgePairLaw (N n) d).map (bundle (h n) hd u (w n) e)).map (keep c):=by
   rw [Measure.map_map hc'.measurable (measurable_of_finite _)];congr 1;funext s;exact Prod.ext rfl (he _).symm
 simpa only [←eq] using ht
#print axioms actual
end Vu.DefectActualSignedSwitchInvariant
