import PNormalPathLaw
open Finset
open scoped NNReal
noncomputable section
namespace PNormalUpper
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def scale (a : ℝ) (A : I→J→ℝ) : I→J→ℝ := fun r c => a*A r c

lemma scaled_mult (a : ℝ) (ha : a≠0) (A : I→J→ℝ) (i r : I) (j : J) :
    mult (scale a A) i r j = mult A i r j := by
  unfold mult scale
  by_cases h : A i j=0
  · simp [h]
  · field_simp

lemma scaled_schur (a : ℝ) (ha : a≠0) (A : I→J→ℝ) (i : I) (j : J) :
    schur (scale a A) i j = scale a (schur A i j) := by
  funext r c
  unfold schur
  rw [scaled_mult a ha]
  unfold scale
  ring

lemma scaled_weight (p a : ℝ) (ha : a≠0) (A : I→J→ℝ) (R : Finset I) (j : J) (i : I) :
    weight p (scale a A) R j i = weight p A R j i := by
  unfold weight column scale
  simp_rw [power_mul,←mul_sum]
  have hpow : power p a≠0 := power_ne_zero ha
  exact mul_div_mul_left _ _ hpow

lemma scaled_lFactor (a : ℝ) (ha : a≠0) (ps : List (I×J)) (A : I→J→ℝ)
    (R : Finset I) (C : Finset J) :
    lFactor ps (scale a A) R C = lFactor ps A R C := by
  induction ps generalizing A R C with
  | nil => rfl
  | cons ij ps ih =>
    funext r k
    simp [lFactor,scaled_mult a ha,scaled_schur a ha,ih]

lemma scaled_uFactor (a : ℝ) (ha : a≠0) (ps : List (I×J)) (A : I→J→ℝ)
    (R : Finset I) (C : Finset J) :
    uFactor ps (scale a A) R C = scale a (uFactor ps A R C) := by
  induction ps generalizing A R C with
  | nil => funext r k; simp [uFactor,scale]
  | cons ij ps ih =>
    funext r k
    simp only [uFactor,scaled_schur a ha,ih,scale]
    split_ifs <;> simp

lemma scaled_pathEval (p a : ℝ) (ha : a≠0) (F:List (I×J)→ℝ≥0) (js : List J)
    (A : I→J→ℝ) (R : Finset I) (C : Finset J) :
    pathEval p F js (scale a A) R C = pathEval p F js A R C := by
  induction js generalizing F A R C with
  | nil => rfl
  | cons j js ih =>
    simp only [pathEval,scaled_weight p a ha,scaled_schur a ha]
    apply sum_congr rfl
    intro i hi
    rw [ih]

lemma maxRowSum_scale {n:ℕ} (hn:0<n) (a : ℝ) (A : Fin n→Fin n→ℝ) :
    maxRowSum (scale a A) = ‖a‖₊*maxRowSum A := by
  have hNE : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨i,hi,he⟩:=exists_mem_eq_sup univ hNE (fun i=>∑ j:Fin n,‖A i j‖₊)
  obtain ⟨k,hk,hkE⟩:=exists_mem_eq_sup univ hNE (fun i=>∑ j:Fin n,‖scale a A i j‖₊)
  have hiE : maxRowSum A = ∑ j:Fin n,‖A i j‖₊ := by simpa [maxRowSum] using he
  have hkS : maxRowSum (scale a A) = ∑ j:Fin n,‖scale a A k j‖₊ := by simpa [maxRowSum] using hkE
  have hrow (r : Fin n) :
      (∑ j:Fin n,‖scale a A r j‖₊)=‖a‖₊*(∑ j:Fin n,‖A r j‖₊) := by
    simp [scale,nnnorm_mul,Finset.mul_sum]
  apply le_antisymm
  · rw [hkS,hrow]
    exact mul_le_mul_left' (le_sup (f:=fun i=>∑ j:Fin n,‖A i j‖₊) hk) _
  · rw [hiE,← hrow]
    exact le_sup (f:=fun i=>∑ j:Fin n,‖scale a A i j‖₊) hi

lemma expectedActual_scale {n:ℕ} (hn:0<n) (p a : ℝ) (ha:a≠0) (A : Fin n→Fin n→ℝ) :
    expectedActual p n (scale a A)=‖a‖₊*expectedActual p n A := by
  unfold expectedActual
  have he (ps : List (Fin n×Fin n)) :
      maxRowSum (lFactor ps (scale a A) univ univ)*maxRowSum (uFactor ps (scale a A) univ univ)=
      ‖a‖₊*(maxRowSum (lFactor ps A univ univ)*maxRowSum (uFactor ps A univ univ)) := by
    rw [scaled_lFactor a ha,scaled_uFactor a ha,maxRowSum_scale hn]
    ring
  simp_rw [he]
  rw [scaled_pathEval p a ha,pathEval_mul]

def expectedGrowth (p:ℝ) (n:ℕ) (A:Fin n→Fin n→ℝ):ℝ≥0 :=
  expectedActual p n A/maxRowSum A

theorem expectedGrowth_bound {n:ℕ}(hn:0<n)(p:ℝ)(hp:2≤p)(A:Fin n→Fin n→ℝ)
    (hA:0<maxRowSum A) :
    expectedGrowth p n A≤(n:ℝ≥0)*(2*n+n^2+n*((2:ℝ≥0)^p)^n*n^2) := by
  let a : ℝ := (↑(maxRowSum A) : ℝ)⁻¹
  have ha : 0<a := inv_pos.mpr (by exact_mod_cast hA)
  have hnorm : ‖a‖₊=(maxRowSum A)⁻¹ := by
    apply NNReal.eq
    simp [a,Real.norm_eq_abs,abs_of_pos ha]
  have hs : maxRowSum (scale a A)=1 := by rw [maxRowSum_scale hn,hnorm,inv_mul_cancel₀ hA.ne']
  have h := expected_actual_bound hn p hp (scale a A) hs.le
  rw [expectedActual_scale hn p a ha.ne',hnorm] at h
  unfold expectedGrowth
  simpa [div_eq_mul_inv,mul_comm] using h

#print axioms expectedActual_scale
#print axioms expectedGrowth_bound
end PNormalUpper
