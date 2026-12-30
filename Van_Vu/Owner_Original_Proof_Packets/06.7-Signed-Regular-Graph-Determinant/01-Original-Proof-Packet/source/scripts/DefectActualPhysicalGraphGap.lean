import scripts.DefectActualHHWGraphGap
import scripts.DefectActualMicroscopicTransfer
import scripts.DefectCanonicalSourceSpectrum
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open scoped Topology BigOperators Classical
namespace Vu.DefectActualPhysicalGraphGap
open Vu.DefectCountingTents Vu.DefectParticleTents Vu.DefectGaussianSampleTents Vu.DefectActualHHWGraphGap
theorem fixed_tent_gap (Ω : ℕ→Type*) [∀ n,MeasurableSpace (Ω n)]
    (μ : (n:ℕ)→Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)] (N : ℕ→ℕ)
    (x : (n:ℕ)→Ω n→Fin (N n)→ℝ) (hx : ∀ n, Measurable (x n))
    (C : ℕ→ℝ) (hC : Tendsto C atTop (𝓝 0))
    (hweak : ∀ j, Tendsto (fun n=>∫ ω, particleTest (centered j) (x n ω) ∂(μ n))
      atTop (𝓝 (C j))) :
    ∀ ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧∀ᶠ n in atTop,(μ n {ω | ∃i,|x n ω i|<δ}).toReal<ε:=by
  intro ε hε
  obtain ⟨j,hj⟩ := (hC.eventually (gt_mem_nhds (show (0:ℝ)<ε/4 by positivity))).exists
  have hweak' := (hweak j).eventually (gt_mem_nhds (show C j<ε/2 by linarith))
  have hr := radius_pos j
  refine ⟨radius j/8,by positivity,?_⟩
  filter_upwards [hweak'] with n hn
  let A:Set (Ω n):={ω|∃i,|x n ω i|<radius j/8}
  have hm:MeasurableSet A:=by
    change MeasurableSet {ω:Ω n|∃i,|x n ω i|<radius j/8}
    simpa only [setOf_exists] using MeasurableSet.iUnion (fun i=>measurableSet_lt (((measurable_pi_apply i).comp (hx n)).abs) measurable_const)
  have h01 : Integrable (fun ω=>particleTest (centered j) (x n ω)) (μ n) := by
    apply (integrable_const (μ:=μ n) (1:ℝ)).mono'
      (((particleTest_cont _).measurable.comp (hx n)).aestronglyMeasurable)
    filter_upwards with ω
    change ‖clip _‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (clip_mem _).1]
    exact (clip_mem _).2
  have hle := integral_mono
    ((integrable_const (μ:=μ n) (1:ℝ)).indicator hm) (h01.const_mul 2)
    (f:=A.indicator (fun _=>(1:ℝ))) (g:=fun ω=>2*particleTest (centered j) (x n ω))
    (fun ω=>by
      by_cases hω : ω∈A
      · obtain ⟨i,hi⟩ := hω
        rw [indicator_of_mem (show ω∈A from ⟨i,hi⟩)]
        change 1 ≤ 2 * particleTest (centered j) (x n ω)
        linarith [detect_particle (x n ω) i j hi.le]
      · rw [indicator_of_not_mem hω]
        exact mul_nonneg (by norm_num) (clip_mem _).1)
  rw [integral_indicator hm,setIntegral_const,integral_const_mul] at hle
  simp only [smul_eq_mul,mul_one,measureReal_def] at hle
  exact hle.trans_lt (by linarith)

theorem source_gap (d : ℕ) (hd : 3≤d) (N : ℕ→ℕ) (hN : ∀ n,0<N n)
    (hlim : Tendsto N atTop atTop) [∀ n,Nonempty (RegularGraph (N n) d)]
    (E : ℝ) (hE : E^2<4*((d:ℝ)-1)) :
    ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧∀ᶠ n in atTop,((regularGraphLaw (N n) d)
      {g | ∃ i, |(N n:ℝ)*(Real.pi*KestenMcKay.rawDensity d E)*
        (CanonicalSpectrum.graphValue g i-E)|<δ}).toReal<ε := by
  letI (n:ℕ):IsProbabilityMeasure (regularGraphLaw (N n) d):=regularGraphLaw_isProbability _ _
  have hs:=sine_tent_limit
  apply fixed_tent_gap (fun n=>RegularGraph (N n) d)
    (fun n=>regularGraphLaw (N n) d) N
    (fun n g i=>(N n:ℝ)*(Real.pi*KestenMcKay.rawDensity d E)*(CanonicalSpectrum.graphValue g i-E))
    (fun n=>measurable_of_finite _) _ hs
  intro j
  have hw := uniform_regular_graph_bulk_universality d hd N hN hlim E hE (test (centered j))
  have he (n : ℕ) :
      (∫ ξ,test (centered j) ξ ∂(regularGraphLaw (N n) d).map
        (uniformGraphPointProcess d (N n) E (Real.pi*KestenMcKay.rawDensity d E))) =
      ∫ g, particleTest (centered j) (fun i=>(N n:ℝ)*(Real.pi*KestenMcKay.rawDensity d E)*
        (CanonicalSpectrum.graphValue g i-E)) ∂regularGraphLaw (N n) d := by
    rw [integral_map (measurable_uniformGraphPointProcess _ _ _ _).aemeasurable
      (test (centered j)).continuous.aestronglyMeasurable]
    simp only [uniformGraphPointProcess,finite_test]
  simpa only [he] using hw

theorem density (d:ℕ)(hd:3≤d):Real.pi*KestenMcKay.rawDensity d 0=Vu.DefectActualMicroscopicTransfer.densityZero d:=by
 have h:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
 unfold KestenMcKay.rawDensity Vu.DefectActualMicroscopicTransfer.densityZero
 rw [zero_pow (by decide : (2:ℕ)≠0),sub_zero,sub_zero,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
 norm_num;field_simp [Real.pi_ne_zero,h.ne'];ring
theorem exists_test {N d:ℕ} (g:RegularGraph N d) (P:ℝ→Prop):
 (∃i,P (CanonicalSpectrum.graphValue g i)) ↔ ∃i,P (Vu.DefectActualSpectralLog.actualEigenvalue (Vu.DefectCanonicalSourceSpectrum.localGraph g) i):=by
 have hm:=Vu.DefectCanonicalSourceSpectrum.source_graphValue_multiset g
 have h (x:ℝ):(∃i,CanonicalSpectrum.graphValue g i=x) ↔ (∃i,Vu.DefectActualSpectralLog.actualEigenvalue (Vu.DefectCanonicalSourceSpectrum.localGraph g) i=x):=by
   have he:=congrArg (fun l:Multiset ℝ=>x∈l) hm
   simpa [Vu.DefectRealComplexSpectrumBridge.rootList] using Iff.of_eq he
 constructor
 · rintro ⟨i,hi⟩;obtain ⟨j,hj⟩:=(h _).mp ⟨i,rfl⟩;exact ⟨j,hj.symm ▸ hi⟩
 · rintro ⟨i,hi⟩;obtain ⟨j,hj⟩:=(h _).mpr ⟨i,rfl⟩;exact ⟨j,hj.symm ▸ hi⟩
theorem actual (d:ℕ) (hd:3≤d) (N:ℕ→ℕ) (hN:∀n,0<N n) (hlim:Tendsto N atTop atTop) [∀n,Nonempty (RegularGraph (N n) d)]:
 ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧∀ᶠ n in atTop,(Vu.DefectUniformGraphEndpoint.regularGraphLaw (N n) d).real
    {g|∃i,|Vu.DefectActualMicroscopicTransfer.scaledEigenvalue g i|<δ}<ε:=by
 have hE:(0:ℝ)^2<4*((d:ℝ)-1):=by
   have hd':(3:ℝ)≤d:=by exact_mod_cast hd
   nlinarith only [hd']
 have hs:=source_gap d hd N hN hlim 0 hE;rw [density d hd] at hs;simp only [sub_zero] at hs
 intro ε hε;obtain ⟨δ,hδ,h⟩:=hs ε hε;refine ⟨δ,hδ,?_⟩
 filter_upwards [h] with n hn
 have he:{g:RegularGraph (N n) d|∃i,|(N n:ℝ)*Vu.DefectActualMicroscopicTransfer.densityZero d*CanonicalSpectrum.graphValue g i|<δ}=
   {g|∃i,|Vu.DefectActualMicroscopicTransfer.scaledEigenvalue (Vu.DefectCanonicalSourceSpectrum.localGraph g) i|<δ}:=by
   ext g;exact exists_test g (fun x=>|(N n:ℝ)*Vu.DefectActualMicroscopicTransfer.densityZero d*x|<δ)
 rw [he] at hn;exact hn
#print axioms source_gap
#print axioms actual
end Vu.DefectActualPhysicalGraphGap
