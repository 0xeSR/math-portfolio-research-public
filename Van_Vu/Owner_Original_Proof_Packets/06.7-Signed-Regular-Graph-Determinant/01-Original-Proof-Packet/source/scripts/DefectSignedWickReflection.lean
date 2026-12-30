import scripts.DefectActualSignedCenteredField
import GeneralizedBulk.Exterior.GaussianOrdinaryLaw
import BourgadeHuang.NevanlinnaDividedDifference
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
noncomputable section
open MeasureTheory Filter BourgadeHuang GeneralizedBulk GeneralizedBulk.Gaussian GeneralizedBulk.Exterior
open scoped Topology Classical
namespace Vu.DefectSignedWickReflection
variable {S I:Type*}[MeasurableSpace S][Countable I]
theorem kernel (s:AnchoredCountingState)(hs:anchoredLinearCoefficient s=0){w v:ℂ}(hw:w.im≠0)(hv:v.im≠0):
 particleKernel s (w,false) (v,false)=anchoredDividedDifference s w v:=by simp [particleKernel,particleCoefficient,anchoredDividedDifference,hs,hw,hv]
theorem window (X:S→PresentedState I)(p:Parameters)(R:ℝ)(w:ℂ)(hw:w.im≠0)(z:S × (I→Fin 4→ℝ))(i j:Fin 4):
 star (globalWindowField X p R (w,false) z i j)=globalWindowField X p R (star w,false) z i j:=by
 have hv:(star w).im≠0:=by simpa using hw
 simp only [globalWindowField,Complex.star_def,Complex.conj_tsum]
 congr 1;funext k
 by_cases hx:(X z.1).location k∈Set.Icc (-R) R
 · simpa [globalWindowTerm,hx,particleCoefficient,hw,hv,Complex.star_def]
 · simp [globalWindowTerm,hx]
variable (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) P)(p:Parameters)
theorem conv (w:ℂ)(i j:Fin 4):
 TendstoInMeasure (P.prod (iidLaw (markLaw p.p) I)) (fun n:ℕ=>fun z=>globalWindowField X p n (w,false) z i j) atTop
 (fun z=>constructedField P X hX hm p (w,false) z i j):=by
 let Q:=P.prod (iidLaw (markLaw p.p) I)
 letI:IsProbabilityMeasure Q:=by dsimp [Q];infer_instance
 let e:=fun n (z:S × (I→Fin 4→ℝ))=>‖globalWindowField X p (n:ℕ) (w,false) z i j-constructedField P X hX hm p (w,false) z i j‖
 have hp:=Vu.DefectActualSignedCenteredField.prob P X hX hm p (fun n:ℕ=>(n:ℝ)) tendsto_natCast_atTop_atTop (w,false) i j
 apply tendstoInMeasure_iff_norm.mpr;intro ε hε
 apply (ENNReal.tendsto_toReal_iff (fun n=>measure_ne_top Q _) (by simp : (0:ENNReal)≠⊤)).mp
 simp only [ENNReal.toReal_zero]
 apply Metric.tendsto_nhds.mpr;intro δ hδ
 filter_upwards [hp (ε/2) (δ/2) (half_pos hε) (half_pos hδ)] with n hn
 have hsub:{z|ε≤e n z}⊆{z|ε/2<e n z}:=fun z hz=>lt_of_lt_of_le (half_lt_self hε) hz
 have h:=ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono hsub)
 change dist ((Q {z|ε≤e n z}).toReal) 0<δ
 rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
 exact h.trans_lt (hn.trans_lt (half_lt_self hδ))
theorem entry(w:ℂ)(hw:w.im≠0)(i j:Fin 4):
 (fun z=>star (constructedField P X hX hm p (w,false) z i j))=ᵐ[P.prod (iidLaw (markLaw p.p) I)](fun z=>constructedField P X hX hm p (star w,false) z i j):=by
 have h₁:=conv P X hX hm p w i j
 have h₂:=conv P X hX hm p (star w) i j
 apply tendstoInMeasure_ae_unique _ h₂
 apply tendstoInMeasure_iff_norm.mpr;intro ε hε
 convert (tendstoInMeasure_iff_norm.mp h₁ ε hε) using 1
 funext n;congr 1;ext z;simp only [Set.mem_setOf_eq,←window X p n w hw z i j,←star_sub,norm_star]
#print axioms kernel
#print axioms window
#print axioms entry
end Vu.DefectSignedWickReflection
