import scripts.DefectActualMesoscopicGraphWard
/-! First tester under the literal uniform finite regular simple graph
law, for all Nη≥1, η≤1 simultaneously. No uncontrolled conditional
matrix entries, variances, or geometry hypotheses are left. -/
noncomputable section
open MeasureTheory Filter Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicCompression
open Vu.DefectActualMesoscopicRemovableTest Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicFirstTester
set_option maxHeartbeats 600000 in
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β χ A₀ T:ℝ,0<β ∧0<χ ∧0<A₀ ∧0<T ∧∃B:(n:ℕ)→Set (RegularGraph (N n) (m+2)),(∀n,MeasurableSet (B n)) ∧
 ∀ᶠ n in atTop,(regularGraphLaw (N n) (m+2)).real (B n)ᶜ≤T*(N n:ℝ)^(-β) ∧
 ∀G∈B n,∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→
 let G₀:=localGraph G;let μ:=signal G₀ η;let c:=max ‖A (N n) (m+2) η μ‖ ‖J (N n) (m+2) η μ‖
 ‖(𝔼 s:Pair G₀,g (detₛ (X G₀ η s) (Y G₀ η s) (Z G₀ η s)))-g (D (N n) (m+2) η μ)‖≤
 (6+180*c^2)*48*(8*μ.im/((N n:ℝ)*η)+A₀*(N n:ℝ)^(-χ)):=by
 obtain ⟨β,χ,A₀,T,hβ,hχ,hA,hT,B,hB,h⟩:=Vu.DefectActualMesoscopicGraphWard.actual hm N hn hl
 refine ⟨β,χ,A₀,T,hβ,hχ,hA,hT,B,hB,?_⟩
 filter_upwards [h] with n hn'
 refine ⟨hn'.1,?_⟩
 intro G hG η hη hη₁ hscale G₀ μ c
 have hc:0≤c:=(norm_nonneg _).trans (le_max_left _ _)
 have hE:=Vu.DefectActualMesoscopicPhysicalEnergy.actual G₀ η _ (hn n) (by omega) hη (hn'.2 G hG η hη hη₁ hscale)
 have h₀:=Vu.DefectActualMesoscopicConditionalBias.graph G₀ η c (hn n) (by omega) hη hc (le_max_left _ _) (le_max_right _ _)
 apply h₀.trans;rw [mul_assoc];exact mul_le_mul_of_nonneg_left hE (by positivity)
#print axioms actual
end Vu.DefectActualMesoscopicFirstTester
