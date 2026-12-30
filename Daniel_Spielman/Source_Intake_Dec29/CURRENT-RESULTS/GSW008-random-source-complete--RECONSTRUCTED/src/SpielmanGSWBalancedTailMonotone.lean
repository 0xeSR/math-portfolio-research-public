import SpielmanGSWBalancedTailScalar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
namespace SpielmanGSWBalancedTailScalar
open Set
noncomputable section

def aa (x t:ℝ) := (1+x)/2*Real.exp t
def bb (x t:ℝ) := (1-x)/2*Real.exp (-t)
def mm (x t:ℝ) := (aa x t-bb x t)/(aa x t+bb x t)

lemma aa_nonneg {x t:ℝ} (hx:|x|≤1) : 0≤aa x t := by
  unfold aa
  exact mul_nonneg (by linarith [(abs_le.mp hx).1]) (Real.exp_nonneg _)
lemma bb_nonneg {x t:ℝ} (hx:|x|≤1) : 0≤bb x t := by
  unfold bb
  exact mul_nonneg (by linarith [(abs_le.mp hx).2]) (Real.exp_nonneg _)
lemma ab_pos {x t:ℝ} (hx:|x|≤1) : 0<aa x t+bb x t := by
  rcases lt_or_ge (-1:ℝ) x with h|h
  · have ha : 0<aa x t := by
      unfold aa
      exact mul_pos (by linarith) (Real.exp_pos _)
    linarith [bb_nonneg (t:=t) hx]
  · have hb : 0<bb x t := by
      unfold bb
      exact mul_pos (by linarith) (Real.exp_pos _)
    linarith [aa_nonneg (t:=t) hx]
lemma mm_unit {x t:ℝ} (hx:|x|≤1) : |mm x t|≤1 := by
  have h := ab_pos (t:=t) hx
  have ha := aa_nonneg (t:=t) hx
  have hb := bb_nonneg (t:=t) hx
  unfold mm
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ h).2
    linarith
  · apply (div_le_iff₀ h).2
    linarith

lemma aa_deriv (x t:ℝ) : HasDerivAt (aa x) (aa x t) t := by
  exact (Real.hasDerivAt_exp t).const_mul _
lemma bb_deriv (x t:ℝ) : HasDerivAt (bb x) (-bb x t) t := by
  have h := ((hasDerivAt_id t).neg.exp).const_mul ((1-x)/2)
  convert h using 1 <;> simp [bb] <;> ring
lemma mm_deriv (x t:ℝ) (hx:|x|≤1) :
    HasDerivAt (mm x) (1-(mm x t)^2) t := by
  have ha := aa_deriv x t
  have hb := bb_deriv x t
  have h := (ha.sub hb).div (ha.add hb) (ab_pos (t:=t) hx).ne'
  convert h using 1
  unfold mm
  simp only [Pi.add_apply,Pi.sub_apply]
  field_simp [(ab_pos (t:=t) hx).ne']
  ring

lemma mm_zero (x:ℝ) : mm x 0=x := by
  unfold mm aa bb
  simp
  rw [show (1+x)/2+(1-x)/2=1 by ring,show (1+x)/2-(1-x)/2=x by ring,div_one]

lemma mm_lipschitz_origin (x t:ℝ) (hx:|x|≤1) : |mm x t-x|≤|t| := by
  have hd : ∀ y∈(univ:Set ℝ), DifferentiableAt ℝ (mm x) y :=
    fun y _ => (mm_deriv x y hx).differentiableAt
  have hb : ∀ y∈(univ:Set ℝ), ‖deriv (mm x) y‖≤1 := by
    intro y hy
    rw [(mm_deriv x y hx).deriv,Real.norm_eq_abs,abs_le]
    have hy' := abs_le.mp (mm_unit (t:=y) hx)
    constructor <;> nlinarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_univ : Convex ℝ (univ:Set ℝ))
    (mem_univ (0:ℝ)) (mem_univ t)
  simpa [Real.norm_eq_abs,mm_zero] using h

lemma M_factor (x t:ℝ) : M x t=Real.exp (-x*t)*(aa x t+bb x t) := by
  unfold M aa bb
  rw [mul_add]
  have ha : Real.exp (-x*t)*Real.exp t=Real.exp ((1-x)*t) := by
    rw [←Real.exp_add]; congr 1;ring
  have hb : Real.exp (-x*t)*Real.exp (-t)=Real.exp ((-1-x)*t) := by
    rw [←Real.exp_add]; congr 1;ring
  linear_combination -((1+x)/2)*ha-((1-x)/2)*hb

lemma M_deriv (x t:ℝ) (hx:|x|≤1) :
    HasDerivAt (M x) (M x t*(mm x t-x)) t := by
  have h := (((hasDerivAt_id t).const_mul (-x)).exp).mul ((aa_deriv x t).add (bb_deriv x t))
  convert h using 1
  · funext s; exact M_factor x s
  · rw [M_factor]; unfold mm
    simp only [Pi.add_apply,id_eq]
    field_simp [(ab_pos (t:=t) hx).ne']; ring

lemma psd_cross (A B eta C D delta:ℝ)
    (hA:0≤A) (hB:0≤B) (hC:0≤C) (hD:0≤D)
    (heta:eta^2≤A*B) (hdel:delta^2≤C*D) :
    2 * |eta| * |delta|≤A*D+B*C := by
  have h1 : eta^2*delta^2≤(A*B)*(C*D) :=
    mul_le_mul heta hdel (sq_nonneg _) (mul_nonneg hA hB)
  have h2 : (2 * |eta| * |delta|)^2≤(A*D+B*C)^2 := by
    rw [mul_pow,mul_pow,sq_abs,sq_abs]
    nlinarith [sq_nonneg (A*D-B*C)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp h2

theorem source_monotone_proved : SourceMonotone := by
  intro x eta eta' A B A' B' hx hA hB heta hAA hBB hd
  let C := A'-A
  let D := B'-B
  let delta := eta'-eta
  have hC:0≤C := sub_nonneg.mpr hAA
  have hD:0≤D := sub_nonneg.mpr hBB
  have hd' : delta^2≤C*D := hd
  have cross := psd_cross A B eta C D delta hA hB hC hD heta hd'
  let f : ℝ→ℝ := fun s=>F x (eta+s*delta) (A+s*C) (B+s*D)
  have hder (s:ℝ) : HasDerivAt f
      (f s*((mm x (eta+s*delta)-x)*delta-((A+s*C)*D+(B+s*D)*C)/2)) s := by
    have h1 := ((hasDerivAt_id s).mul_const delta).const_add eta
    have h2 := ((hasDerivAt_id s).mul_const C).const_add A
    have h3 := ((hasDerivAt_id s).mul_const D).const_add B
    have hm := (M_deriv x (eta+s*delta) hx).comp s h1
    have he := (((h2.mul h3).neg).div_const 2).exp
    convert hm.mul he using 1
    · funext t
      simp only [f,F,Function.comp_apply,Pi.mul_apply,Pi.neg_apply,id_eq]
      congr 2 <;> ring
    · simp [f,F] <;> ring
  have hnon (s:ℝ) (hs:s∈Set.Icc (0:ℝ) 1) : 0≤A+s*C ∧ 0≤B+s*D ∧
      (eta+s*delta)^2≤(A+s*C)*(B+s*D) := by
    have hcross : 2 * eta * delta ≤ A*D+B*C := by
      calc
        _ ≤ 2 * |eta| * |delta| := by
          rw [show 2 * eta * delta=2*(eta*delta) by ring,show 2 * |eta| * |delta|=2 * (|eta| * |delta|) by ring,←abs_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
        _ ≤ _ := cross
    refine ⟨add_nonneg hA (mul_nonneg hs.1 hC),add_nonneg hB (mul_nonneg hs.1 hD),?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hcross hs.1,mul_le_mul_of_nonneg_left hd' (sq_nonneg s)]
  have hsign (s:ℝ) (hs:s∈Set.Icc (0:ℝ) 1) :
      f s*((mm x (eta+s*delta)-x)*delta-((A+s*C)*D+(B+s*D)*C)/2)≤0 := by
    obtain ⟨hAs,hBs,hets⟩:=hnon s hs
    have hcross := psd_cross (A+s*C) (B+s*D) (eta+s*delta) C D delta hAs hBs hC hD hets hd'
    have hM := mm_lipschitz_origin x (eta+s*delta) hx
    have hh : (mm x (eta+s*delta)-x)*delta≤ |eta+s*delta| * |delta| := by
      calc
        _ ≤ |(mm x (eta+s*delta)-x)*delta| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
    have hf : 0≤f s := F_nonneg _ _ _ _ hx
    exact mul_nonpos_of_nonneg_of_nonpos hf (by linarith)
  have hanti : AntitoneOn f (Set.Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · intro s hs; exact (hder s).continuousAt.continuousWithinAt
    · intro s hs; exact (hder s).differentiableAt.differentiableWithinAt
    · intro s hs; rw [(hder s).deriv]; exact hsign s (interior_subset hs)
  have hh := hanti (by norm_num : (0:ℝ)∈Set.Icc 0 1) (by norm_num : (1:ℝ)∈Set.Icc 0 1) (by norm_num)
  simpa [f,C,D,delta] using hh

#print axioms source_monotone_proved
end
end SpielmanGSWBalancedTailScalar
