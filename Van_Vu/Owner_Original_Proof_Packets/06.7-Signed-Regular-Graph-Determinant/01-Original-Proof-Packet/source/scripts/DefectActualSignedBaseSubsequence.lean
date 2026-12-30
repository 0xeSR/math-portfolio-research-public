import scripts.DefectActualSignedMarkedCompactness
import scripts.DefectActualSignedPhysicalTags
import GeneralizedBulk.Gaussian.WeakCharacteristic
/-! Every subsequence admits a tagged microscopic base law. On that law the
product of the two graphs' phase tags is bounded by one, and its expectation
is exactly the limit of finite graph expectations. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis GeneralizedBulk.Gaussian GeneralizedBulk.External
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedWindowField
open scoped Topology Classical BigOperators
namespace Vu.DefectActualSignedBaseSubsequence
abbrev Base:=Vu.DefectActualSignedMarkedCompactness.Base
def val(z:Base):ℂ:=z.2.1*z.2.2
theorem cval:Continuous val:=(continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd)
def cap(x:ℂ):ℂ:=(max 1 ‖x‖)⁻¹ • x
theorem ccap:Continuous cap:=((continuous_const.max continuous_norm).inv₀ (fun x=>ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul continuous_id
theorem cb(x:ℂ):‖cap x‖≤1:=by
 unfold cap;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←div_eq_inv_mul]
 exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr (le_max_right _ _)
theorem ce(x:ℂ)(h:‖x‖≤1):cap x=x:=by simp [cap,max_eq_left h]
def test:BoundedContinuousFunction Base ℂ:=BoundedContinuousFunction.ofNormedAddCommGroup (cap ∘ val) (ccap.comp cval) 1 (fun x=>cb _)
theorem prod_bound(z:ℂ × ℂ)(h:‖z‖≤1):‖z.1*z.2‖≤1:=by
 change max ‖z.1‖ ‖z.2‖≤1 at h
 rw [norm_mul];exact mul_le_one₀ (max_le_iff.mp h).1 (norm_nonneg _) (max_le_iff.mp h).2
theorem support {Ω:ℕ→Type*}[∀n,MeasurableSpace (Ω n)]
 (P:∀n,Measure (Ω n))[∀n,IsProbabilityMeasure (P n)](f:∀n,Ω n→Base)(mf:∀n,Measurable (f n))(hb:∀n z,‖val (f n z)‖≤1)
 (ν:Measure Base)[IsProbabilityMeasure ν](hw:WeakLawConverges (fun n=>(P n).map (f n)) ν):
 (∀ᵐ x ∂ν,‖val x‖≤1) ∧ Tendsto (fun n=>∫x,val (f n x) ∂P n) atTop (𝓝 (∫z,val z ∂ν)):=by
 letI (n:ℕ):IsProbabilityMeasure ((P n).map (f n)):=isProbabilityMeasure_map (mf n).aemeasurable
 have hfail(n):((P n).map (f n)).real {x|1<‖val x‖}=0:=by
   rw [Measure.real,Measure.map_apply (mf n) (isOpen_lt continuous_const cval.norm).measurableSet]
   simp only [show (f n) ⁻¹' {x|1<‖val x‖}=∅ by ext x;simpa using not_lt.mpr (hb n x),measure_empty,ENNReal.toReal_zero]
 have h:=weak_limit_continuous_le_of_failure_probability _ ν hw (fun z=>‖val z‖) cval.norm 1 (by simpa only [hfail] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ))))
 have ht:=weakLaw_complex_integral _ ν hw test
 have hn(n):(∫z,test z ∂(P n).map (f n))=∫x,val (f n x) ∂P n:=by
   rw [integral_map (mf n).aemeasurable test.continuous.measurable.aestronglyMeasurable];apply integral_congr_ae;exact Eventually.of_forall (fun x=>ce _ (hb n x))
 have he:(∫z,test z ∂ν)=∫x,val x ∂ν:=integral_congr_ae (h.mono (fun z hz=>ce _ hz))
 exact ⟨h,by simpa only [hn,he] using ht⟩
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (M:ℕ→UniformEnsemble d N→ℂ × ℂ)(mM:∀n,Measurable (M n))(bM:∀n z,‖M n z‖≤1)(r:ℕ→ℕ):
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 ∃ (ν:ProbabilityMeasure Base)(t:ℕ→ℕ),StrictMono t ∧ WeakLawConverges (fun n=>P.map (fun z=>(D.microscopicCountingState (r (t n)) z 0 p.scale 0,M (r (t n)) z))) ν:=by
 intro p D P
 let A:=fun n z=>D.microscopicCountingState (r n) z 0 p.scale 0
 have mA(n):Measurable (A n):=D.measurable_microscopicCountingState (r n) 0 p.scale 0
 have ha:=D.isTight_microscopic_states_of_uniform_anchor_tails P 0 p.scale 0 r (D.anchor_cap_without_estimate_premises P (canonicalSpectralData_uniform d N hn hi) hd 0 p.scale (Vu.DefectActualSignedFieldTruncation.centralBulk d hd) p.scale_pos)
 let pad:=fun (_:ℕ) (_:UniformEnsemble d N)=>(0:Fin 1→ℝ)
 obtain ⟨ξ,t,ht,hw⟩:=Vu.DefectActualSignedMarkedCompactness.sub (fun _=>P) A (fun n=>M (r n)) pad mA (fun n=>mM (r n)) (fun _=>measurable_const) ha 1 (fun n=>bM (r n)) (fun n=>by simp [pad]) 0 (fun n=>by simp [pad])
 let ν:=ξ.map measurable_fst.aemeasurable
 refine ⟨ν,t,ht,?_⟩
 have H:=weakLaw_map _ _ hw Prod.fst continuous_fst
 have he:∀n,Measurable (fun x=>( (A (t n) x,M (r (t n)) x),pad (t n) x)):=fun n=>((mA _).prodMk (mM _)).prodMk measurable_const
 simp only [Measure.map_map measurable_fst (he _)] at H;exact H
#print axioms support
#print axioms actual
end Vu.DefectActualSignedBaseSubsequence
