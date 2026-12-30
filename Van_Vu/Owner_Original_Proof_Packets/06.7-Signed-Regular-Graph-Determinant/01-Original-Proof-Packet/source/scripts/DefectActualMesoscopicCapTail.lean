import scripts.DefectActualMesoscopicUniformCap
import GeneralizedBulk.Analysis.CappedScalarRates
/-! Uniform in every real height at each N, even for Y_N. On the
polynomially good base event, clipped moments are bounded by constants
at every fixed order; the above-cap tail is smaller than any chosen
fixed inverse power of log N. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical Topology
open GeneralizedBulk.Analysis Vu.DefectCanonicalSourceSpectrum Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicCapTail
theorem mark {N d:ℕ}[Nonempty (RegularGraph N d)](G:Set (RegularGraph N d))(f:RegularGraph N d→ℝ)(B L:ℝ)(hL:0≤L)(q:ℕ):
 L^q*(regularGraphLaw N d).real {g | g∈G ∧ B+L≤f g}≤
 (∫g,min (goodExcess G f B g) L^q ∂regularGraphLaw N d):=by
 letI:=regularGraphLaw_isProbability N d
 let F:=fun g=>(min (goodExcess G f B g) L)^q
 have hE:{g|g∈G ∧ B+L≤f g}⊆{g|L^q≤F g}:=by
   intro g hg;change L^q≤(min (goodExcess G f B g) L)^q
   have h: L≤goodExcess G f B g:=by unfold goodExcess;rw [if_pos hg.1];exact (show L≤f g-B by linarith only [hg.2]).trans (le_max_right _ _)
   rw [min_eq_right h]
 have hF(g):0≤F g:=pow_nonneg (le_min (goodExcess_nonneg G f B g) hL) _
 have hm:=mul_meas_ge_le_integral_of_nonneg (μ:=regularGraphLaw N d) (Filter.Eventually.of_forall hF) (integrable_finiteUniform_real F) (L^q)
 exact (mul_le_mul_of_nonneg_left (measureReal_mono hE) (pow_nonneg hL q)).trans hm
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β T B a:ℝ,0<β ∧0<T ∧0<B ∧0<a ∧∃G:(n:ℕ)→Set (RegularGraph (N n) (m+2)),(∀n,MeasurableSet (G n)) ∧
 ∀q:ℕ,∃C:ℝ,0<C ∧∀ᶠ n in atTop,(regularGraphLaw (N n) (m+2)).real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧
 ∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→let L:=a*(logarithmicCap (N n):ℝ)
 (∫g,min (goodExcess (G n) (fun g=>‖signal (localGraph g) η‖) B g) L^q ∂regularGraphLaw (N n) (m+2))≤C ∧
 L^q*(regularGraphLaw (N n) (m+2)).real {g | g∈G n ∧ B+L≤‖signal (localGraph g) η‖}≤C:=by
 obtain ⟨β,T,B,a,hβ,hT,hB,ha,G,hG,h⟩:=Vu.DefectActualMesoscopicUniformCap.actual hm N hn hl
 refine ⟨β,T,B,a,hβ,hT,hB,ha,G,hG,?_⟩;intro q
 let b:ℝ:=4+2*((m+2:ℕ):ℝ);let ε:=fun n=>b/(N n:ℝ)+T*(N n:ℝ)^(-β)
 have hb:0≤b:=by dsimp [b];positivity
 have he(n):0≤ε n:=add_nonneg (div_nonneg hb (Nat.cast_nonneg _)) (mul_nonneg hT.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
 have hε:=scalar_tail_error_polynomial N hn (fun n=>T*(N n:ℝ)^(-β)) b T β hb hT.le (Filter.Eventually.of_forall (fun _=>le_rfl))
 have hlim:=logarithmic_capped_moment_bound_tendsto N hl ε he (b+T) (min 1 β) a (add_nonneg hb hT.le) (lt_min zero_lt_one hβ) hε q
 let C:=|a^q*geometricMomentConstant q|+1
 have hc:a^q*geometricMomentConstant q<C:=by dsimp [C];linarith only [le_abs_self (a^q*geometricMomentConstant q)]
 refine ⟨C,by dsimp [C];positivity,?_⟩
 filter_upwards [h,hlim.eventually (gt_mem_nhds hc)] with n hN hbound
 refine ⟨hN.1,?_⟩;intro η hη hη₁ hs L
 have hh:=(hN.2 η hη hη₁ hs (logarithmicCap (N n)) q).trans hbound.le
 exact ⟨hh,(mark (G n) _ B L (mul_nonneg ha.le (Nat.cast_nonneg _)) q).trans hh⟩
#print axioms mark
#print axioms actual
end Vu.DefectActualMesoscopicCapTail
