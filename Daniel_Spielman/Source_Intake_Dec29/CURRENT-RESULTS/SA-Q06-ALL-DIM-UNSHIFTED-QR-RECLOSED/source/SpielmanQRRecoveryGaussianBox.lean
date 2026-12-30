import SpielmanGaussianTranslationGeneral
open MeasureTheory ProbabilityTheory Set Finset
open scoped Topology
open scoped NNReal ENNReal
namespace QRRecovery
open SmoothedGaussian
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 4)

def traceIso : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { toFun := fun x=>WithLp.toLp 2 ![(x 0+x 3)/Real.sqrt 2,x 1,x 2,(x 0-x 3)/Real.sqrt 2]
      invFun := fun x=>WithLp.toLp 2 ![(x 0+x 3)/Real.sqrt 2,x 1,x 2,(x 0-x 3)/Real.sqrt 2]
      left_inv := by
        intro x
        ext i
        fin_cases i
        · change ((x 0+x 3)/Real.sqrt 2+(x 0-x 3)/Real.sqrt 2)/Real.sqrt 2=x 0
          have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
          field_simp
          nlinarith only [h,congrArg (fun t:ℝ=>x 0*t) h]
        · rfl
        · rfl
        · change ((x 0+x 3)/Real.sqrt 2-(x 0-x 3)/Real.sqrt 2)/Real.sqrt 2=x 3
          have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
          field_simp
          nlinarith only [h,congrArg (fun t:ℝ=>x 3*t) h]
      right_inv := by
        intro x
        ext i
        fin_cases i
        · change ((x 0+x 3)/Real.sqrt 2+(x 0-x 3)/Real.sqrt 2)/Real.sqrt 2=x 0
          have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
          field_simp
          nlinarith only [h,congrArg (fun t:ℝ=>x 0*t) h]
        · rfl
        · rfl
        · change ((x 0+x 3)/Real.sqrt 2-(x 0-x 3)/Real.sqrt 2)/Real.sqrt 2=x 3
          have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
          field_simp
          nlinarith only [h,congrArg (fun t:ℝ=>x 3*t) h]
      map_add' := by intro x y; ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' := by intro c x; ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring }
  norm_map' := by
    intro x
    have h : ‖(WithLp.toLp 2 ![(x 0+x 3)/Real.sqrt 2,x 1,x 2,(x 0-x 3)/Real.sqrt 2] : Space)‖^2=‖x‖^2 := by
      simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
      have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      field_simp <;>
      nlinarith only [hh,congrArg (fun t:ℝ=>x 0^2*t) hh,congrArg (fun t:ℝ=>x 1^2*t) hh,
        congrArg (fun t:ℝ=>x 2^2*t) hh,congrArg (fun t:ℝ=>x 3^2*t) hh]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.le |>.antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.ge)

def box (N:ℕ) : Set Space := {g | |g 0|≤1/(32*(N+1:ℝ)) ∧ |g 3|≤1/32 ∧ g 1∈Set.Icc 1 (5/4) ∧ g 2∈Set.Icc 1 (5/4)}
theorem box_measurable (N:ℕ) : MeasurableSet (box N) := by
  unfold box
  exact (measurableSet_le (f:=fun g:Space => |g 0|) (by fun_prop) measurable_const).inter
    ((measurableSet_le (f:=fun g:Space => |g 3|) (by fun_prop) measurable_const).inter
      ((isClosed_Icc.measurableSet.preimage (show Measurable (fun g:Space => g 1) by fun_prop)).inter
        (isClosed_Icc.measurableSet.preimage (show Measurable (fun g:Space => g 2) by fun_prop))))

def densityLower (v:ℝ≥0) := gaussianPDFReal 0 v 2

theorem scalar_lower (v:ℝ≥0) (hv:v≠0) (a b:ℝ) (ha: -2≤a) (hab:a≤b) (hb:b≤2) :
    ENNReal.ofReal ((b-a)*densityLower v) ≤ gaussianReal 0 v (Set.Icc a b) := by
  have hp := gaussianPDFReal_pos 0 v 2 hv
  rw [gaussianReal_apply _ hv]
  calc
    _ = ∫⁻ x in Set.Icc a b, ENNReal.ofReal (densityLower v) := by
      rw [lintegral_const,Measure.restrict_apply_univ, Real.volume_Icc, mul_comm]
      exact ENNReal.ofReal_mul hp.le
    _ ≤ _ := setLIntegral_mono' isClosed_Icc.measurableSet (fun x hx=>ENNReal.ofReal_le_ofReal (by
      have hx2 : x^2≤4 := by nlinarith [mul_nonneg (show 0≤2-x by linarith [hx.2]) (show 0≤2+x by linarith [hx.1])]
      unfold densityLower gaussianPDFReal
      simp only [sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith))

def radii (N:ℕ) : Fin 4→ℝ := ![1/(32*(N+1:ℝ)),1/8,1/8,1/32]
def centers : Fin 4→ℝ := ![0,9/8,9/8,0]

theorem box_product (N:ℕ) : box N =
    (WithLp.ofLp : Space→Fin 4→ℝ) ⁻¹' Set.pi univ (fun i=>Set.Icc (centers i-radii N i) (centers i+radii N i)) := by
  ext x
  change (|x 0|≤1/(32*(N+1:ℝ)) ∧ |x 3|≤1/32 ∧ x 1∈Set.Icc 1 (5/4) ∧ x 2∈Set.Icc 1 (5/4)) ↔
    (fun i : Fin 4 => x i) ∈ Set.univ.pi (fun i=>Set.Icc (centers i-radii N i) (centers i+radii N i))
  rw [Set.mem_univ_pi]
  constructor
  · intro h i
    rcases h with ⟨h0,h3,h1,h2⟩
    fin_cases i
    · simpa [centers,radii,abs_le] using h0
    · norm_num [centers,radii] at *
      exact h1
    · norm_num [centers,radii] at *
      exact h2
    · simpa [centers,radii,abs_le] using h3
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · simpa [centers,radii,abs_le] using h 0
    · simpa [centers,radii,abs_le] using h 3
    · have hh := h 1
      norm_num [centers,radii, Set.mem_Icc] at hh ⊢
      exact hh
    · have hh := h 2
      change x 2 ∈ Set.Icc ((9:ℝ)/8-1/8) ((9:ℝ)/8+1/8) at hh
      norm_num [Set.mem_Icc] at hh ⊢
      exact hh

theorem centered_box_lower (v:ℝ≥0) (hv:v≠0) (N:ℕ) :
    ENNReal.ofReal ((densityLower v)^4/(4096*(N+1:ℝ))) ≤ isotropic v (box N) := by
  let S := fun i:Fin 4=>Set.Icc (centers i-radii N i) (centers i+radii N i)
  have hm : Measurable (WithLp.toLp 2 : (Fin 4→ℝ)→Space) := (MeasurableEquiv.toLp 2 _).measurable
  rw [isotropic,Measure.map_apply hm (box_measurable N),box_product]
  have hpre : (WithLp.toLp 2 : (Fin 4→ℝ)→Space) ⁻¹' ((WithLp.ofLp : Space→Fin 4→ℝ) ⁻¹' Set.pi univ S)=Set.pi univ S := rfl
  rw [hpre,Measure.pi_pi]
  have hr (i:Fin 4) : 0≤radii N i := by fin_cases i <;> simp [radii] <;> positivity
  have hr' : radii N 0≤1/32 := by
    change 1/(32*(N+1:ℝ))≤1/32
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have hr8 (i:Fin 4) : radii N i≤1/8 := by
    fin_cases i
    · exact hr'.trans (by norm_num)
    all_goals norm_num [radii]
  have hc0 (i:Fin 4) : 0≤centers i := by fin_cases i <;> norm_num [centers]
  have hc8 (i:Fin 4) : centers i≤9/8 := by fin_cases i <;> norm_num [centers]
  have hsc (i:Fin 4) : ENNReal.ofReal (2*radii N i*densityLower v) ≤ gaussianReal 0 v (S i) := by
    have h := scalar_lower v hv (centers i-radii N i) (centers i+radii N i)
      (by linarith [hr8 i,hc0 i])
      (by linarith [hr i]) (by linarith [hr8 i,hc8 i])
    convert h using 2 <;> ring
  calc
    _ = ∏ i:Fin 4, ENNReal.ofReal (2*radii N i*densityLower v) := by
      rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity [hr i,gaussianPDFReal_pos 0 v 2 hv])]
      congr 1; simp [Fin.prod_univ_four,radii]; field_simp <;> ring
    _ ≤ _ := Finset.prod_le_prod' (fun i _=>hsc i)

#print axioms centered_box_lower
end
end QRRecovery
