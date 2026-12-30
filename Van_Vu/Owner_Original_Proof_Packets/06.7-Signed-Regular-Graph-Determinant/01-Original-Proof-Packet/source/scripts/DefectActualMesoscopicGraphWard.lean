import scripts.DefectActualMesoscopicSourceSampling
import scripts.DefectActualMesoscopicPhysicalEnergy
import GeneralizedBulk.Graph.UniformEnsemble
/-! Eliminate any auxiliary graph sequence: this is a single good subset
of actual simple graphs under the literal marginal graph measure for
each admissible size, all pure-imaginary heights simultaneously. -/
noncomputable section
open MeasureTheory Filter Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External.RegularSpectralData
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualMesoscopicSourceSampling
open Vu.DefectActualMesoscopicPhysicalEnergy Vu.DefectActualMesoscopicCompression
open Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicGraphWard
theorem real_expected {N d:ℕ}(G:Gph N d)(hn:0<N)(hd:0<d)(F:Pair (localGraph G)→ℝ):
 (∫w,F (pair G w) ∂uniformOrientedProposals N d)=𝔼 s,F s:=by
 letI:Nonempty (Fin N):=⟨⟨0,hn⟩⟩;letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
 unfold uniformOrientedProposals;rw [integral_finiteUniform_real]
 calc
   _=𝔼 w,F (pair G w):=by rw [Fintype.expect_eq_sum_div_card];ring
   _=_:=Fintype.expect_equiv (pair G) _ _ (fun _=>rfl)
variable (d:ℕ)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)
theorem matrix(n:ℕ)(ω:UniformEnsemble d N)(η:ℝ):
 (canonicalSpectralData d N hn hl).resolvent n ω (spectralParameter 0 η)=(shifted (localGraph (ω n)) η)⁻¹:=by
 have h:=Vu.DefectRealComplexSpectrumBridge.lift_adj (localGraph (ω n))
 change (((ω n).val.adjMatrix ℝ).map Complex.ofReal-(spectralParameter 0 η)•(1:Matrix (Fin (N n)) _ ℂ))⁻¹=_
 rw [show ((ω n).val.adjMatrix ℝ).map Complex.ofReal=(ω n).val.adjMatrix ℂ from h]
 simp only [spectralParameter,Complex.ofReal_zero,zero_add];rfl
theorem universal(n:ℕ)(ω:UniformEnsemble d N)(η:ℝ)(hd:0<d)(i j:Fin 4):
 (𝔼 s:Pair (localGraph (ω n)),‖cen (ent (localGraph (ω n)) η i j) s‖^2)=
 ∫s,‖(canonicalSpectralData d N hn hl).resolvent n ω (spectralParameter 0 η) ((canonicalSpectralData d N hn hl).proposalEndpoints n ω s i) ((canonicalSpectralData d N hn hl).proposalEndpoints n ω s j)-(canonicalSpectralData d N hn hl).proposalMean n ω (spectralParameter 0 η) i j‖^2 ∂uniformOrientedProposals (N n) d:=by
 have he(s):(canonicalSpectralData d N hn hl).resolvent n ω (spectralParameter 0 η) ((canonicalSpectralData d N hn hl).proposalEndpoints n ω s i) ((canonicalSpectralData d N hn hl).proposalEndpoints n ω s j)=ent (localGraph (ω n)) η i j (pair (ω n) s):=by rw [matrix d N hn hl n ω η];rfl
 rw [←(canonicalSpectralData d N hn hl).proposalMean_integral_entry n ω hd]
 simp_rw [he];rw [expected (ω n) (hn n) hd]
 exact (real_expected (ω n) (hn n) hd (fun s=>‖cen (ent (localGraph (ω n)) η i j) s‖^2)).symm
theorem scalar(n:ℕ)(ω:UniformEnsemble d N)(η:ℝ):(canonicalSpectralData d N hn hl).scalarResolvent n ω (spectralParameter 0 η)=signal (localGraph (ω n)) η:=by
 unfold GeneralizedBulk.External.RegularSpectralData.scalarResolvent;rw [matrix d N hn hl n ω η];unfold signal;ring
set_option maxHeartbeats 800000 in
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β χ A T:ℝ,0<β ∧0<χ ∧0<A ∧0<T ∧∃G:(n:ℕ)→Set (RegularGraph (N n) (m+2)),(∀n,MeasurableSet (G n)) ∧
 ∀ᶠ n in atTop,(regularGraphLaw (N n) (m+2)).real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧
 ∀g∈G n,∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→∀i j:Fin 4,
 (𝔼 s:Pair (localGraph g),‖cen (ent (localGraph g) η i j) s‖^2)≤8*(signal (localGraph g) η).im/((N n:ℝ)*η)+A*(N n:ℝ)^(-χ):=by
 let D₀:=canonicalSpectralData (m+2) N hn hl;let P:=uniformEnsembleLaw (m+2) N
 obtain ⟨β,χ,A,T,hβ,hχ,hA,hT,B,hBm,hB⟩:=Vu.DefectActualMesoscopicSharpWard.actual D₀ P (canonicalSpectralData_uniform (m+2) N hn hl) hm
 let G:=fun n=>{g:RegularGraph (N n) (m+2)|∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→∀i j:Fin 4,
  (𝔼 s:Pair (localGraph g),‖cen (ent (localGraph g) η i j) s‖^2)≤8*(signal (localGraph g) η).im/((N n:ℝ)*η)+A*(N n:ℝ)^(-χ)}
 have hG(n):MeasurableSet (G n):=(Set.to_countable _).measurableSet
 refine ⟨β,χ,A,T,hβ,hχ,hA,hT,G,hG,?_⟩
 filter_upwards [hB] with n h
 have hb: B n⊆(fun ω:UniformEnsemble (m+2) N=>ω n) ⁻¹' (G n):=by
   intro ω hω η hη hη₁ ht i j
   rw [universal (m+2) N hn hl n ω η (by omega),←scalar (m+2) N hn hl n ω η]
   exact h.2 ω hω η hη hη₁ ht i j
 constructor
 · rw [←uniformEnsembleLaw_map_eval (m+2) N n,Measure.real,Measure.map_apply (measurable_pi_apply n) (hG n).compl]
   exact (measureReal_mono (μ:=P) (compl_subset_compl.mpr hb)).trans h.1
 · exact fun g hg=>hg
#print axioms universal
#print axioms actual
end Vu.DefectActualMesoscopicGraphWard
