import scripts.DefectActualMesoscopicPhysicalSlope
/-! Uniform differentiated centered resolvent bound on the actual
finite regular graph measure. -/
noncomputable section
open MeasureTheory Filter Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicPhysicalSlope
open Vu.DefectActualMesoscopicGrowingBudget Vu.DefectActualMesoscopicCompression
open Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicGraphSlope
set_option maxHeartbeats 800000 in
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β χ A T:ℝ,0<β ∧0<χ ∧0<A ∧0<T ∧∃G:(n:ℕ)→Set (RegularGraph (N n) (m+2)),(∀n,MeasurableSet (G n)) ∧
 ∀ᶠ n in atTop,(regularGraphLaw (N n) (m+2)).real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧
 ∀g∈G n,∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→(deg m (N n:ℝ):ℝ)*η^2≤1→∀i j:Fin 4,
 (𝔼 s:Pair (localGraph g),‖physical (localGraph g) η i j s‖^2)≤72*(signal (localGraph g) η).im/((N n:ℝ)*η)+A*(N n:ℝ)^(-χ):=by
 let D₀:=canonicalSpectralData (m+2) N hn hl;let P:=uniformEnsembleLaw (m+2) N
 obtain ⟨β,χ,A,T,hβ,hχ,hA,hT,B,hBm,hB⟩:=Vu.DefectActualMesoscopicSharpSlope.actual D₀ P (canonicalSpectralData_uniform (m+2) N hn hl) hm
 let G:=fun n=>{g:RegularGraph (N n) (m+2)|∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→(deg m (N n:ℝ):ℝ)*η^2≤1→∀i j:Fin 4,
  (𝔼 s:Pair (localGraph g),‖physical (localGraph g) η i j s‖^2)≤72*(signal (localGraph g) η).im/((N n:ℝ)*η)+A*(N n:ℝ)^(-χ)}
 have hG(n):MeasurableSet (G n):=(Set.to_countable _).measurableSet
 refine ⟨β,χ,A,T,hβ,hχ,hA,hT,G,hG,?_⟩
 filter_upwards [hB] with n h
 have hb: B n⊆(fun ω:UniformEnsemble (m+2) N=>ω n) ⁻¹' (G n):=by
   intro ω hω η hη hη₁ ht hM i j
   rw [←Vu.DefectActualMesoscopicGraphWard.real_expected (ω n) (hn n) (show 0 < m+2 by omega) (fun s=>‖physical (localGraph (ω n)) η i j s‖^2)]
   simp_rw [sample N hn hl n ω η hη (show 0 < m+2 by omega)]
   rw [←Vu.DefectActualMesoscopicGraphWard.scalar (m+2) N hn hl n ω η]
   exact h.2 ω hω η hη hη₁ ht hM i j
 constructor
 · rw [←uniformEnsembleLaw_map_eval (m+2) N n,Measure.real,Measure.map_apply (measurable_pi_apply n) (hG n).compl]
   exact (measureReal_mono (μ:=P) (compl_subset_compl.mpr hb)).trans h.1
 · exact fun g hg=>hg
#print axioms actual
end Vu.DefectActualMesoscopicGraphSlope
