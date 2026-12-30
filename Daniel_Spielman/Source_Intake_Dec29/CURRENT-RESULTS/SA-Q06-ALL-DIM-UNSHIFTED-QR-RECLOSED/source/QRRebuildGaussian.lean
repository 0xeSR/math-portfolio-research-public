import SpielmanQRRecoveryFinal
open MeasureTheory ProbabilityTheory Set Metric SmoothedGaussian
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace QRRebuild
noncomputable section
variable {α:Type*} [Fintype α]
abbrev G := EuclideanSpace ℝ α

theorem full_support (v : ℝ≥0) (hv : v≠0) : (isotropic (ι:=α) v).IsOpenPosMeasure := by
  letI : ∀ i : α, (gaussianReal 0 v).IsOpenPosMeasure := fun _ => (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  unfold isotropic
  exact (PiLp.continuous_toLp 2 (fun _ : α => ℝ)).isOpenPosMeasure_map (WithLp.equiv 2 (α→ℝ)).symm.surjective

theorem residual_norm_bound (w x : G (α:=α)) (hw : ‖w‖=1) : ‖residual w x‖≤2*‖x‖ := by
  have hc : |normalCoord w x|≤‖x‖ := by
    unfold normalCoord
    simpa [hw] using abs_real_inner_le_norm x w
  unfold SmoothedGaussian.residual
  calc
    _ ≤ ‖x‖+‖normalCoord w x • w‖ := norm_sub_le _ _
    _ = ‖x‖+|normalCoord w x| := by rw [norm_smul,Real.norm_eq_abs,hw,mul_one]
    _ ≤ _ := by linarith

theorem residual_ball_pos (v : ℝ≥0) (hv : v≠0) (w : G (α:=α)) (hw : ‖w‖=1)
    (R : ℝ) (hR : 0<R) : 0<((isotropic v).map (residual w)) (closedBall 0 R) := by
  letI := full_support (α:=α) v hv
  rw [Measure.map_apply (residual_measurable w) isClosed_closedBall.measurableSet]
  have hb : (ball (0:G (α:=α)) (R/2)).Nonempty := ⟨0,by simp [hR]⟩
  apply lt_of_lt_of_le (isOpen_ball.measure_pos (isotropic v) hb)
  apply measure_mono
  intro x hx
  simp only [mem_preimage,mem_closedBall,dist_zero_right]
  have hh : ‖x‖<R/2 := by simpa [Metric.mem_ball,dist_zero_right] using hx
  linarith [residual_norm_bound w x hw]

def strip (w : G (α:=α)) (R : ℝ) (f : G (α:=α)→ℝ) (eps : ℝ) (N : ℕ) : Set (G (α:=α)) :=
  {g | ‖residual w g‖≤R ∧ |normalCoord w g-f (residual w g)|≤eps/(N+1:ℝ)}

theorem strip_measurable (w : G (α:=α)) (R : ℝ) (f : G (α:=α)→ℝ) (hf : Measurable f) (eps : ℝ) (N : ℕ) :
    MeasurableSet (strip w R f eps N) := by
  unfold strip
  exact (measurableSet_le ((residual_measurable w).norm) measurable_const).inter
    (measurableSet_le (((normal_measurable w).sub (hf.comp (residual_measurable w))).abs) measurable_const)

theorem strip_bound (w : G (α:=α)) (hw:‖w‖=1) (R : ℝ) (f : G (α:=α)→ℝ)
    (hf : ∀ z,‖z‖≤R→|f z|≤1) (eps : ℝ) (he:0<eps) (he1:eps≤1) (N:ℕ)
    (g : G (α:=α)) (hg:g∈strip w R f eps N) : ‖g‖≤R+2 := by
  obtain ⟨hz,ht⟩ := hg
  have hdiv : eps/(N+1:ℝ)≤1 := by
    apply (div_le_iff₀ (by positivity)).2; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hcoord : |normalCoord w g|≤2 := by
    have h := abs_add_le (normalCoord w g-f (residual w g)) (f (residual w g))
    rw [sub_add_cancel] at h
    linarith [hf _ hz]
  calc
    ‖g‖ = ‖residual w g+normalCoord w g • w‖ := by simp [SmoothedGaussian.residual]
    _ ≤ ‖residual w g‖+‖normalCoord w g • w‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,hw,mul_one]; linarith

theorem centered_strip_lower (v : ℝ≥0) (hv : v≠0) (w : G (α:=α)) (hw : ‖w‖=1)
    (R : ℝ) (hR : 0<R) (f : G (α:=α)→ℝ) (hf : Measurable f)
    (hf1 : ∀ z, ‖z‖≤R→|f z|≤1) (eps : ℝ) (he:0<eps) (he1:eps≤1) (N:ℕ) :
    ENNReal.ofReal (2*eps*QRRecovery.densityLower v/(N+1:ℝ))*
      ((isotropic v).map (residual w)) (closedBall 0 R) ≤ isotropic v (strip w R f eps N) := by
  let ν := (isotropic v).map (residual w)
  let D : Set (ℝ×G (α:=α)) := {p | p.2∈closedBall 0 R ∧ |p.1-f p.2|≤eps/(N+1:ℝ)}
  have hD : MeasurableSet D := (isClosed_closedBall.measurableSet.preimage measurable_snd).inter
    (measurableSet_le ((measurable_fst.sub (hf.comp measurable_snd)).abs) measurable_const)
  have hmap : Measurable (fun g:G (α:=α)=>(normalCoord w g,residual w g)) := (normal_measurable w).prodMk (residual_measurable w)
  have hpre : (fun g:G (α:=α)=>(normalCoord w g,residual w g)) ⁻¹' D=strip w R f eps N := by
    ext g; simp [D,strip,mem_closedBall,dist_zero_right]
  rw [←hpre,←Measure.map_apply hmap hD,gaussian_coord_residual_product v w hw,Measure.prod_apply_symm hD]
  let c := ENNReal.ofReal (2*eps*QRRecovery.densityLower v/(N+1:ℝ))
  change c*ν (closedBall 0 R) ≤ ∫⁻ z, gaussianReal 0 v ((fun x=>(x,z)) ⁻¹' D) ∂ν
  rw [←lintegral_indicator_one isClosed_closedBall.measurableSet,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz:z∈closedBall (0:G (α:=α)) R
  · simp only [indicator_of_mem hz,Pi.one_apply,mul_one]
    let d := eps/(N+1:ℝ)
    have hd : 0≤d := by dsimp [d]; positivity
    have hd1:d≤1 := by dsimp [d]; apply (div_le_iff₀ (by positivity)).2; linarith [Nat.cast_nonneg (α:=ℝ) N]
    have hfb : |f z|≤1 := hf1 z (by simpa [mem_closedBall,dist_zero_right] using hz)
    have h := QRRecovery.scalar_lower v hv (f z-d) (f z+d) (by linarith [(abs_le.mp hfb).1]) (by linarith) (by linarith [(abs_le.mp hfb).2])
    have hsub : Icc (f z-d) (f z+d) ⊆ (fun x=>(x,z)) ⁻¹' D := by
      intro x hx; exact ⟨hz,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
    calc
      c=ENNReal.ofReal ((f z+d-(f z-d))*QRRecovery.densityLower v) := by unfold c d; congr 1; ring
      _ ≤ _ := h.trans (measure_mono hsub)
  · simp [hz]

theorem arbitrary_center_harmonic (v : ℝ≥0) (hv : v≠0) (w : G (α:=α)) (hw : ‖w‖=1)
    (R : ℝ) (hR : 0<R) (f : G (α:=α)→ℝ) (hf : Measurable f)
    (hf1 : ∀ z, ‖z‖≤R→|f z|≤1) (eps : ℝ) (he:0<eps) (he1:eps≤1)
    (astar a : G (α:=α)) (S : ℕ→Set (G (α:=α))) (hS : ∀ N,MeasurableSet (S N))
    (hsub : ∀ N g, g∈strip w R f eps N→g+astar∈S N) :
    (∫⁻ g : G (α:=α),∑' N:ℕ,(S N).indicator (fun _ : G (α:=α)=>(1:ℝ≥0∞)) (g+a) ∂isotropic v)=⊤ := by
  let ν := (isotropic v).map (residual w)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (residual_measurable w).aemeasurable
  have hp : 0<ν (closedBall 0 R) := residual_ball_pos v hv w hw R hR
  have hpfin : ν (closedBall 0 R) ≠ ⊤ := measure_ne_top _ _
  let c : ℝ≥0 := ⟨2*eps*QRRecovery.densityLower v,by unfold QRRecovery.densityLower; positivity [gaussianPDFReal_pos 0 v 2 hv]⟩
  have hc : c≠0 := by
    have hh : 0<(c:ℝ) := by dsimp [c,QRRecovery.densityLower]; positivity [gaussianPDFReal_pos 0 v 2 hv]
    exact_mod_cast hh.ne'
  let u := astar-a
  let d : ℝ≥0 := ⟨Real.exp (-(‖u‖*(R+2)+‖u‖^2/2)/(v:ℝ)),by positivity⟩
  have hd : d≠0 := by
    have hh : 0<(d:ℝ) := by dsimp [d]; positivity
    exact_mod_cast hh.ne'
  let K : ℝ≥0 := d*c*(ν (closedBall 0 R)).toNNReal
  have hK : K≠0 := by unfold K; exact mul_ne_zero (mul_ne_zero hd hc) (ENNReal.toNNReal_ne_zero.mpr ⟨hp.ne',hpfin⟩)
  let U : ℕ→Set (G (α:=α)) := fun N=>{g|g+a∈S N}
  have hU : ∀ N,MeasurableSet (U N) := fun N=>(hS N).preimage (measurable_id.add measurable_const)
  have hmass (N:ℕ) : (K:ℝ≥0∞)/(N+1)≤ isotropic v (U N) := by
    have h := FeasibilitySmoothed.translate_bounded_lower v hv (strip w R f eps N) (strip_measurable w R f hf eps N)
      u (R+2) ‖u‖ (by linarith) le_rfl (strip_bound w hw R f hf1 eps he he1 N)
    have hdom : {g:G (α:=α)|g-u∈strip w R f eps N} ⊆ U N := by
      intro g hg
      have hh := hsub N (g-u) hg
      change g+a∈S N
      have heq : g-u+astar=g+a := by dsimp [u]; abel
      rwa [heq] at hh
    have hconvert : ENNReal.ofReal (2*eps*QRRecovery.densityLower v/(N+1:ℝ))=(c:ℝ≥0∞)/(N+1) := by
      change ENNReal.ofReal ((c:ℝ)/(N+1:ℝ))=(c:ℝ≥0∞)/(N+1)
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_eq_coe_nnreal c.coe_nonneg,ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_one]; rfl
    have h1 := centered_strip_lower v hv w hw R hR f hf hf1 eps he he1 N
    rw [hconvert] at h1
    have h2 : (d:ℝ≥0∞)*((c:ℝ≥0∞)/(N+1)*ν (closedBall 0 R))≤(d:ℝ≥0∞)*isotropic v (strip w R f eps N) := mul_le_mul_left' h1 _
    have h3 : (K:ℝ≥0∞)/(N+1)=(d:ℝ≥0∞)*((c:ℝ≥0∞)/(N+1)*ν (closedBall 0 R)) := by
      unfold K; push_cast; rw [ENNReal.coe_toNNReal hpfin]; simp only [div_eq_mul_inv]; ac_rfl
    rw [h3]
    apply h2.trans
    change ↑d * isotropic v (strip w R f eps N) ≤ _
    have hDof : (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) := ENNReal.ofReal_coe_nnreal.symm
    rw [hDof]
    exact h.trans (measure_mono hdom)
  have hh := QRRecovery.harmonic_events_infinite (isotropic v) U hU K hK hmass
  convert hh using 1

#print axioms centered_strip_lower
#print axioms arbitrary_center_harmonic
end
end QRRebuild
