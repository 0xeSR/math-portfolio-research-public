import SpielmanC13UnitDepthRecovery
import SpielmanC13AngularMeanRecovery
namespace C13Repair
open MeasureTheory Set SmoothedGaussian BiconicSmoothed
open scoped RealInnerProductSpace ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1400000
variable {m n:ℕ}

def unitFrontierEvent (K:Set (V m)) (C:ProperCone ℝ (V n)) (ε:ℝ):Set (Mat m n):=
  {A | (∃ x∈K,‖x‖=1 ∧ applyMat A x∈C) ∧
       ∀ x∈K,‖x‖=1→applyMat A x∈C→
         ∃ z∈frontier (C:Set (V n)),dist (applyMat A x) z≤ε*angle C}

lemma dual_feasible_iff (C:ProperCone ℝ (V n)) (A:Mat m n) (x:V m):
    Deep (ProperCone.innerDual (C:Set (V n))) 0 A x ↔ applyMat A x∈C:=by
  unfold Deep
  simp only [zero_mul,payoff_eq_inner]
  have he : applyMat A x∈ProperCone.innerDual (ProperCone.innerDual (C:Set (V n)):Set (V n)) ↔ applyMat A x∈C := by rw [ProperCone.innerDual_innerDual C]
  rw [←he]
  constructor
  · intro h
    apply ProperCone.mem_innerDual.mpr
    intro y hy
    simpa only [real_inner_comm] using h y hy
  · intro h y hy
    simpa only [real_inner_comm] using (ProperCone.mem_innerDual.mp h) hy

lemma ball_of_deep (C:ProperCone ℝ (V n))(A:Mat m n)(x:V m)(r:ℝ)
    (h:Deep (ProperCone.innerDual (C:Set (V n))) r A x):
    Metric.ball (applyMat A x) r⊆(C:Set (V n)):=by
  intro z hz
  rw [←ProperCone.innerDual_innerDual C]
  apply ProperCone.mem_innerDual.mpr
  intro y hy
  have h1 := h y hy
  rw [payoff_eq_inner] at h1
  have hzN : ‖z-applyMat A x‖<r:=by rwa [Metric.mem_ball,dist_eq_norm] at hz
  have h2:=neg_le_of_abs_le (abs_real_inner_le_norm (z-applyMat A x) y)
  rw [inner_sub_left] at h2
  have hm:=mul_le_mul_of_nonneg_right hzN.le (norm_nonneg y)
  rw [real_inner_comm z y]
  linarith only [h1,h2,hm]

lemma frontier_outside_ball (C:ProperCone ℝ (V n))(A:Mat m n)(x:V m)(r:ℝ)
    (h:Deep (ProperCone.innerDual (C:Set (V n))) r A x):
    ∀ z∈frontier (C:Set (V n)),r≤dist (applyMat A x) z:=by
  intro z hz
  by_contra! hnear
  have hz' : z∈Metric.ball (applyMat A x) r:=by rw [Metric.mem_ball,dist_comm];exact hnear
  have hi: z∈interior (C:Set (V n)):=(interior_maximal (ball_of_deep C A x r h) Metric.isOpen_ball) hz'
  exact hz.2 hi

lemma frontier_subset_shallow (K:Set (V m))(C:ProperCone ℝ (V n))(ε:ℝ)
    (he:0<ε)(ha:0<angle C):
    unitFrontierEvent K C ε⊆UnitShallow K (ProperCone.innerDual (C:Set (V n))) (2*ε*angle C):=by
  rintro A ⟨⟨x,hx,hxn,hAx⟩,hshall⟩
  refine ⟨⟨x,hx,hxn,(dual_feasible_iff C A x).mpr hAx⟩,?_⟩
  rintro ⟨y,hy,hyn,hdeep⟩
  have h0:Deep (ProperCone.innerDual (C:Set (V n))) 0 A y:=by
    intro z hz
    have hh:=hdeep z hz
    rw [zero_mul]
    exact (mul_nonneg (by positivity) (norm_nonneg z)).trans hh
  obtain ⟨z,hz,hd⟩:=hshall y hy hyn ((dual_feasible_iff C A y).mp h0)
  have hh:=frontier_outside_ball C A y _ hdeep z hz
  nlinarith only [hh,hd,mul_pos he ha]

/-- Actual unit-input absolute frontier layer, scaled by the positive ambient
Gaussian solid angle: an explicit polynomial tail, all centers and variances. -/
theorem unit_frontier_gaussian (K:Set (V m))(hK:IsClosed K)(C:ProperCone ℝ (V n))
    (hn:0<n)(hΘ:0<angle C)(ε:ℝ)(he:0<ε)(a:Mat m n)(v:ℝ≥0)(hv:v≠0):
    isotropic v {g:Mat m n|a+g∈unitFrontierEvent K C ε}≤
    ENNReal.ofReal (128*(m:ℝ)*((m:ℝ)+1)*((n:ℝ)+1)*ε/Real.sqrt (2*Real.pi*v)):=by
  obtain ⟨u,hu,hmargin⟩:=unit_margin_of_angle hn C hΘ
  let δ:=angle C/(16*((n:ℝ)+1))
  have hδ:0<δ:=by dsimp [δ];positivity
  have h:=unit_depth_gaussian K hK (ProperCone.innerDual (C:Set (V n))) (2*ε*angle C) δ (by positivity) hδ u hu hmargin a v hv
  have hsub : {g:Mat m n|a+g∈unitFrontierEvent K C ε}⊆{g:Mat m n|a+g∈UnitShallow K (ProperCone.innerDual (C:Set (V n))) (2*ε*angle C)} := fun g hg=>frontier_subset_shallow K C ε he hΘ hg
  apply (measure_mono hsub).trans
  convert h using 2
  unfold δ threshold
  field_simp [hΘ.ne']
  ring

#print axioms unit_frontier_gaussian
end
end C13Repair
