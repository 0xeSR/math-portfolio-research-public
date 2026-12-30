import SpielmanC13UnitFrontierRecovery
namespace C13Repair
open MeasureTheory Set SmoothedGaussian BiconicSmoothed
open scoped RealInnerProductSpace ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1400000
variable {m n:ℕ}

lemma mat_apply_norm (A:Mat m n)(x:V m)(hx:‖x‖=1):‖applyMat A x‖≤‖A‖:=by
  let z:=applyMat A x
  by_cases hz:z=0
  · change ‖z‖≤‖A‖; rw [hz,norm_zero]; exact norm_nonneg _
  let y:=‖z‖⁻¹•z
  have hy : ‖y‖=1:=norm_smul_inv_norm (𝕜:=ℝ) hz
  have he : ⟪z,y⟫=‖z‖:=by
    unfold y
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hz]
  have h:=abs_real_inner_le_norm A (coeff x y)
  rw [coeff_norm x y hx hy,mul_one,←show payoff A x y=⟪A,coeff x y⟫ from rfl,payoff_eq_inner] at h
  change |⟪z,y⟫|≤‖A‖ at h
  simpa only [he,abs_of_nonneg (norm_nonneg z)] using h

lemma frontier_smul_pos (C:ProperCone ℝ (V n))(z:V n)(hz:z∈frontier (C:Set (V n)))(s:ℝ)(hs:0<s):
    s•z∈frontier (C:Set (V n)):=by
  let F:V n≃ₜV n:=Homeomorph.smulOfNeZero s hs.ne'
  have hC : F '' (C:Set (V n))=(C:Set (V n)):=by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact C.smul_mem hx hs.le
    · intro hw
      refine ⟨s⁻¹•w,C.smul_mem hw (inv_nonneg.mpr hs.le),?_⟩
      change s•(s⁻¹•w)=w
      rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hh:=F.image_frontier (C:Set (V n))
  rw [hC] at hh
  rw [←hh]
  exact ⟨z,hz,rfl⟩

def angularFrontierEvent (K:Set (V m))(C:ProperCone ℝ (V n))(ε:ℝ):Set (Mat m n):=
  {A|(∃x∈K,‖x‖=1 ∧ applyMat A x∈C ∧ applyMat A x≠0) ∧
      ∀x∈K,‖x‖=1→applyMat A x∈C→applyMat A x≠0→
        ∃z∈frontier (C:Set (V n)),dist (normalize (applyMat A x)) z≤ε*angle C}

theorem angular_cap_subset (K:Set (V m))(C:ProperCone ℝ (V n))(ε R:ℝ)
    (he:0<ε)(hR:1≤R)(hΘ:0<angle C):
    angularFrontierEvent K C ε∩{A:Mat m n|‖A‖≤R}⊆
      UnitShallow K (ProperCone.innerDual (C:Set (V n))) (2*(R*ε)*angle C):=by
  rintro A ⟨⟨⟨x,hx,hxn,hAx,hAx0⟩,hshall⟩,hAcap⟩
  refine ⟨⟨x,hx,hxn,(dual_feasible_iff C A x).mpr hAx⟩,?_⟩
  rintro ⟨y,hy,hyn,hdeep⟩
  have hp:0<2*(R*ε)*angle C:=by positivity
  have h0:Deep (ProperCone.innerDual (C:Set (V n))) 0 A y:=by
    intro z hz
    have hh:=hdeep z hz
    rw [zero_mul]
    exact (mul_nonneg hp.le (norm_nonneg z)).trans hh
  have hAy := (dual_feasible_iff C A y).mp h0
  let w:=applyMat A y
  by_cases hw:w=0
  · obtain ⟨z,hz,_⟩:=hshall x hx hxn hAx hAx0
    let t:= (2*(R*ε)*angle C)/(2*(‖z‖+1))
    have ht:0<t:=by positivity
    have htz:=frontier_smul_pos C z hz t ht
    have hbig:=frontier_outside_ball C A y _ hdeep (t•z) htz
    change 2*(R*ε)*angle C≤dist w (t•z) at hbig
    rw [hw,dist_comm (0:V n),dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hbig
    have hh : t*‖z‖<2*(R*ε)*angle C:=by
      dsimp [t]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [mul_pos hp (show 0<‖z‖+2 by positivity)]
    linarith
  · obtain ⟨z,hz,hnear⟩:=hshall y hy hyn hAy hw
    change dist (normalize w) z≤ε*angle C at hnear
    have hwpos:=norm_pos_iff.mpr hw
    have htz:=frontier_smul_pos C z hz ‖w‖ hwpos
    have hbig:=frontier_outside_ball C A y _ hdeep (‖w‖•z) htz
    change 2*(R*ε)*angle C≤dist w (‖w‖•z) at hbig
    have hscale:‖w‖•normalize w=w:=by unfold normalize;rw [smul_smul,mul_inv_cancel₀ hwpos.ne',one_smul]
    have heq : dist w (‖w‖•z)=‖w‖*dist (normalize w) z:=by
      nth_rewrite 1 [←hscale]
      rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hwpos,←dist_eq_norm]
    rw [heq] at hbig
    have hnorm:‖w‖≤R:=(mat_apply_norm A y hyn).trans hAcap
    have hprod:=mul_le_mul_of_nonneg_left hnear hwpos.le
    have hprod' := mul_le_mul_of_nonneg_right hnorm (mul_nonneg he.le hΘ.le)
    nlinarith only [hbig,hprod,hprod',hp]

/-- Actual angular-normalized frontier event on a bounded matrix-norm region. -/
theorem angular_frontier_capped_gaussian (K:Set (V m))(hK:IsClosed K)(C:ProperCone ℝ (V n))
    (hn:0<n)(hΘ:0<angle C)(ε R:ℝ)(he:0<ε)(hR:1≤R)(a:Mat m n)(v:ℝ≥0)(hv:v≠0):
    isotropic v {g:Mat m n|a+g∈angularFrontierEvent K C ε ∧ ‖a+g‖≤R}≤
      ENNReal.ofReal (128*(m:ℝ)*((m:ℝ)+1)*((n:ℝ)+1)*R*ε/Real.sqrt (2*Real.pi*v)):=by
  obtain ⟨u,hu,hmargin⟩:=unit_margin_of_angle hn C hΘ
  let δ:=angle C/(16*((n:ℝ)+1))
  have hδ:0<δ:=by dsimp [δ];positivity
  have h:=unit_depth_gaussian K hK (ProperCone.innerDual (C:Set (V n))) (2*(R*ε)*angle C) δ (by positivity) hδ u hu hmargin a v hv
  have hs:{g:Mat m n|a+g∈angularFrontierEvent K C ε ∧ ‖a+g‖≤R}⊆{g:Mat m n|a+g∈UnitShallow K (ProperCone.innerDual (C:Set (V n))) (2*(R*ε)*angle C)}:=by
    intro g hg
    exact angular_cap_subset K C ε R he hR hΘ (a:=a+g) hg
  apply (measure_mono hs).trans
  convert h using 2
  unfold δ threshold
  field_simp [hΘ.ne']
  ring

#print axioms mat_apply_norm
#print axioms angular_frontier_capped_gaussian
end
end C13Repair
