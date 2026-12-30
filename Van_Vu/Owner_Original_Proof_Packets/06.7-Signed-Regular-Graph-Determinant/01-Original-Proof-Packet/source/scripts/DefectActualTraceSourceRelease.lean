import scripts.DefectActualTraceRemoveSpectralEvent
import scripts.DefectActualWardReleasedWindow
import scripts.DefectActualWardLeadingRelease
/-! The actual centered trace in the drift ODE must be tested on the
fixed geometry event, not a moving spectral event. Release that extra
cutoff at cost uniformly O(1) in N-scaled units. -/
noncomputable section
open LocalLaw Filter Set
open scoped BigOperators Classical Topology
open Vu.DefectActualBicyclicFlux Vu.DefectActualTwoSidedStarBudget Vu.DefectActualClippedChartGuards
 Vu.DefectActualEdgeResolventMoments Vu.DefectActualTreeCavityNormalization Vu.DefectActualTraceOriginalCutoff
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualNativeMomentWindow Vu.DefectActualSourceRescaling Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualTraceSourceRelease
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def drift {N d:ℕ} (G:Graph N d) (η:ℝ):ℂ:=signal G η-center d η
theorem finite (N d R:ℕ) (P:Graph N d→Prop) (F:Graph N d→ℂ) (η:ℝ) (hN:0<N) (hd:3≤d) (hη:0<η) (hl:1/(N:ℝ)≤η)
    (hF:∀G,‖F G‖≤1) (hP:mass (fun G:Graph N d=>good R G ∧ ¬P G)≤2/(N:ℝ)^4):
    (N:ℝ)*‖masked (good R) (fun G=>F G*drift G η)-masked (Ω R P) (fun G=>F G*drift G η)‖≤4:=by
  have hn1:1≤(N:ℝ):=by exact_mod_cast hN
  have hn:0<(N:ℝ):=zero_lt_one.trans_le hn1
  have hi:1/η≤(N:ℝ):=by apply (div_le_iff₀ hη).mpr;simpa only [mul_comm] using (div_le_iff₀ hn).mp hl
  have cap(G:Graph N d):‖F G*drift G η‖≤(N:ℝ)+1:=by
    rw [norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) (hF G)).trans
    exact (norm_sub_le ..).trans (add_le_add ((Vu.DefectActualTraceRemoveSpectralEvent.signal_bound G η hN hη).trans hi) (center_norm d η hd hη))
  have hmask: (fun G:Graph N d=>good R G ∧ ¬Ω R P G)=(fun G=>good R G ∧ ¬P G):=by funext G;apply propext;unfold Ω;tauto
  have h:=mass_to_cost (Ω R P) (good R) (fun G=>F G*drift G η) ((N:ℝ)+1) (fun _ h=>h.1) (by positivity) (fun G _=>cap G)
  rw [hmask] at h
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hP (by positivity))) hn.le).trans
  have hpow:(N:ℝ)^2≤(N:ℝ)^4:=pow_le_pow_right₀ hn1 (by decide)
  have hq:2*(N:ℝ)*((N:ℝ)+1)≤4*(N:ℝ)^4:=by nlinarith only [hpow,mul_nonneg hn.le (sub_nonneg.mpr hn1)]
  rw [show (N:ℝ)*((N+1)*(2/(N:ℝ)^4))=(2*(N:ℝ)*((N:ℝ)+1))/(N:ℝ)^4 by ring,div_le_iff₀ (by positivity : 0<(N:ℝ)^4)];exact hq
theorem native (d:ℕ) (c β:ℝ) (hd:3≤d) (hc:0<c) (hc₁:c<1) (hβ:0<β) (hβc:β≤c/32):
  ∀ᶠ N:ℕ in atTop,let R:=logarithmicRadius (c/4) d N
   Nonempty (Graph N d)→∀η:ℝ,etaLower N 401≤η→∀F:Graph N d→ℂ,(∀G,‖F G‖≤1)→
   (N:ℝ)*‖masked (good R) (fun G=>F G*drift G η)-masked (Ω R (spec N d β η hd)) (fun G=>F G*drift G η)‖≤4:=by
  have hlog:Tendsto (fun N:ℕ=>Real.log (N:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Vu.DefectActualAtHeightFailure.actual d 4 12 400 c β hd (by norm_num) (by norm_num) hc hc₁ hβ hβc,eventually_ge_atTop 2,hlog.eventually_ge_atTop (max 1 (factor d))] with N hf hn hL
  intro R hG η hη F hF
  obtain ⟨hl,hX⟩:=eligible N d η hd (by omega) ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL) hη
  have hn':0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hpos:0<η:=(one_div_pos.mpr hn').trans_le hl
  apply finite N d R _ F η (by omega) hd hpos hl hF
  apply hf hG η hpos;rw [show Real.log (N:ℝ)^(400:ℝ)=Real.log (N:ℝ)^400 from Real.rpow_natCast _ 400]
  exact (div_le_iff₀ hn').mpr (by simpa only [mul_comm] using hX)
#print axioms finite
#print axioms native
end Vu.DefectActualTraceSourceRelease
