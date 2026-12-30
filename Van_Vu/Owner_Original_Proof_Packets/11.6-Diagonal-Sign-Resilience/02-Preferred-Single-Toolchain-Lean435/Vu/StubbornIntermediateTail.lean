module

public import Vu.StubbornIntermediateBoxes
public import Vu.StubbornMomentMarkov

@[expose] public section

namespace Vu.StubbornIntermediateTail
open MeasureTheory Finset
open scoped ENNReal BigOperators
open Vu.StubbornUniformBoxes Vu.StubbornIntermediateBoxes Vu.StubbornMomentMarkov
noncomputable section

def normalizedIntermediate {n : ℕ} (a b : ℝ) (z : Fin n → ℝ) : ℝ :=
    (∫ θ in a..b, ∏ i, |Real.cos (z i*θ)|)/(b-a)

theorem normalizedIntermediate_measurable {n : ℕ} (a b : ℝ) (hab : a<b) :
    Measurable (normalizedIntermediate (n:=n) a b) := by
  have h : Measurable (fun p : (Fin n → ℝ) × ℝ => ∏ i, |Real.cos (p.1 i*p.2)|) := by
    fun_prop
  haveI : IsFiniteMeasure (uniformMeasure a b) :=
    ⟨by rw [uniformMeasure_univ _ _ hab]; exact ENNReal.one_lt_top⟩
  unfold normalizedIntermediate
  simp_rw [← uniform_real_integral_eq_interval _ _ hab]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := uniformMeasure a b)).measurable

theorem normalizedIntermediate_nonneg {n : ℕ} (a b : ℝ) (hab : a<b) (z : Fin n → ℝ) :
    0≤normalizedIntermediate a b z := by
  unfold normalizedIntermediate
  rw [intervalIntegral.integral_of_le hab.le]
  exact div_nonneg (integral_nonneg (fun _ => prod_nonneg (fun _ _ => abs_nonneg _)))
    (sub_nonneg.mpr hab.le)

theorem normalizedIntermediate_le_one {n : ℕ} (a b : ℝ) (hab : a<b) (z : Fin n → ℝ) :
    normalizedIntermediate a b z≤1 := by
  unfold normalizedIntermediate
  rw [← uniform_real_integral_eq_interval _ _ hab]
  haveI : IsProbabilityMeasure (uniformMeasure a b) := ⟨uniformMeasure_univ _ _ hab⟩
  let f := fun θ : ℝ => ∏ i, |Real.cos (z i*θ)|
  have hm : Measurable f := by dsimp [f]; fun_prop
  have h0 (θ : ℝ) : 0≤f θ := prod_nonneg (fun _ _ => abs_nonneg _)
  have h1 (θ : ℝ) : f θ≤1 := prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun _ _ => Real.abs_cos_le_one _)
  have hi : Integrable f (uniformMeasure a b) := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 θ)]; exact h1 θ)
  calc
    _ ≤ ∫ _θ : ℝ, (1:ℝ) ∂uniformMeasure a b := integral_mono hi (integrable_const _) h1
    _ = 1 := by simp

theorem intermediate_tail {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i<u i) (a b c : ℝ) (ha : 0<a) (hab : a<b)
    (hc : 0<c) (hwidth : ∀ i, c≤a*(u i-l i)) (v : ℕ) (hv : 0<v)
    (R : ℝ) (hR : 0<R) :
    Measure.pi (fun i => uniformMeasure (l i) (u i))
       {z : Fin n → ℝ | R ≤ ∫ θ in a..b, ∏ i, |Real.cos (z i*θ)|} ≤
      ENNReal.ofReal (((b-a)/R)^v*
        ((1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ)))^n) := by
  let μ := Measure.pi (fun i => uniformMeasure (l i) (u i))
  haveI : ∀ i, IsProbabilityMeasure (uniformMeasure (l i) (u i)) := fun i => ⟨uniformMeasure_univ _ _ (hlu i)⟩
  haveI : IsProbabilityMeasure μ := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let f := normalizedIntermediate (n:=n) a b
  let A := R/(b-a)
  let B := (((b-a)/R)^v*((1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ)))^n)
  have hba : 0<b-a := sub_pos.mpr hab
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hi : Integrable (fun z => (f z)^v) μ :=
    (integrable_const (1:ℝ)).mono'
      ((normalizedIntermediate_measurable (n:=n) a b hab).pow_const v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (normalizedIntermediate_nonneg a b hab z) _)]
        exact pow_le_one₀ (normalizedIntermediate_nonneg a b hab z)
          (normalizedIntermediate_le_one a b hab z))
  have hM : (∫ z, (f z)^v ∂μ) ≤ A^v*B := by
    have h := uniform_box_intermediate l u hlu a b c ha hab hc hwidth v hv
    have he : A^v*B = ((1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ)))^n := by
      dsimp [A,B]
      rw [← mul_assoc,← mul_pow]
      have he : R/(b-a)*((b-a)/R) = 1 := by field_simp [hR.ne',hba.ne']
      rw [he,one_pow,one_mul]
    rw [he]
    exact h
  have hm := moment_markov μ f v A B hA hB (normalizedIntermediate_nonneg a b hab) hi hM
  apply (measure_mono ?_).trans hm
  intro z hz
  exact (div_le_div_iff_of_pos_right (sub_pos.mpr hab)).mpr hz

/-- An arbitrary fixed exponential rarity for the intermediate range. -/
theorem eventual_intermediate_tail (a0 c0 : ℝ) (ha0 : 0<a0) (hc0 : 0<c0)
    (M : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ N : ℝ, 0<N → ∀ l u : Fin n → ℝ,
      (∀ i, c0*N ≤ u i-l i) →
      Measure.pi (fun i => uniformMeasure (l i) (u i))
        {z : Fin n → ℝ | 1/(N*Real.sqrt n) ≤
          ∫ θ in a0/N..(n:ℝ)^3/N, ∏ i, |Real.cos (z i*θ)|} ≤
            ENNReal.ofReal (1/(2:ℝ)^(M*n)) := by
  let c := a0*c0
  have hc : 0<c := mul_pos ha0 hc0
  let D := (1/Real.pi+1/c)*Real.sqrt (Real.pi^3/2)
  have hD : 0≤D := by dsimp [D]; positivity
  obtain ⟨v,hv⟩ := exists_nat_ge ((D*(2:ℝ)^(M+1))^2+1)
  have hv0 : 0<v := by
    have h : (1:ℝ)≤v := by linarith [sq_nonneg (D*(2:ℝ)^(M+1))]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) h)
  have hq : (1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ)) ≤
      1/(2:ℝ)^(M+1) := by
    have hs : D*(2:ℝ)^(M+1) ≤ Real.sqrt v :=
      (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr (by linarith)
    have hvR : 0<Real.sqrt (v:ℝ) := by positivity
    change (1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ)) ≤ _
    rw [← mul_div_assoc]
    change D/Real.sqrt (v:ℝ) ≤ _
    exact (div_le_div_iff₀ hvR (by positivity)).mpr (by simpa using hs)
  obtain ⟨n1,hn1⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (4*v) (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  obtain ⟨n2,hn2⟩ := exists_nat_gt a0
  refine ⟨max 1 (max n1 n2), ?_⟩
  intro n hn N hN l u hwidth
  have hnpos : 0<n := by omega
  have hn1' : n1≤n := by omega
  have hn2' : n2≤n := by omega
  have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn2R : (n2:ℝ)≤n := by exact_mod_cast hn2'
  have hcube : (n:ℝ)≤(n:ℝ)^3 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hb : a0/N < (n:ℝ)^3/N := by
    exact div_lt_div_of_pos_right (hn2.trans_le (hn2R.trans hcube)) hN
  have hlu (i : Fin n) : l i<u i := by linarith [hwidth i,mul_pos hc0 hN]
  have hcwidth (i : Fin n) : c ≤ (a0/N)*(u i-l i) := by
    calc
      c = (a0/N)*(c0*N) := by dsimp [c]; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hwidth i) (by positivity)
  let R := 1/(N*Real.sqrt n)
  have hR : 0<R := by dsimp [R]; positivity
  refine (intermediate_tail l u hlu (a0/N) ((n:ℝ)^3/N) c (by positivity)
    hb hc hcwidth v hv0 R hR).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hratio : ((n:ℝ)^3/N-a0/N)/R ≤ (n:ℝ)^4 := by
    have hsqrt : Real.sqrt (n:ℝ) ≤ n := (Real.sqrt_le_iff).mpr
      ⟨by positivity, by nlinarith⟩
    calc
      _ = ((n:ℝ)^3-a0)*Real.sqrt n := by dsimp [R]; field_simp <;> ring
      _ ≤ (n:ℝ)^3*Real.sqrt n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ (n:ℝ)^3*(n:ℝ) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = _ := by ring
  have hpoly : (n:ℝ)^(4*v) ≤ (2:ℝ)^n :=
    by simpa only [one_mul] using ((div_lt_iff₀ (by positivity)).mp (hn1 n hn1')).le
  have hle1 := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hb.le) hR.le) hratio v
  have hle2 := pow_le_pow_left₀ (by positivity :
    0≤(1/Real.pi+1/c)*(Real.sqrt (Real.pi^3/2)/Real.sqrt (v:ℝ))) hq n
  calc
    _ ≤ ((n:ℝ)^4)^v*(1/(2:ℝ)^(M+1))^n := mul_le_mul hle1 hle2 (by positivity) (by positivity)
    _ ≤ (2:ℝ)^n*(1/(2:ℝ)^(M+1))^n := by rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = _ := by
      rw [← mul_pow]
      rw [show (2:ℝ)*(1/(2:ℝ)^(M+1)) = 1/(2:ℝ)^M by rw [pow_succ]; field_simp <;> ring]
      rw [div_pow,one_pow,← pow_mul]

#print axioms eventual_intermediate_tail

#print axioms intermediate_tail
end
end Vu.StubbornIntermediateTail
