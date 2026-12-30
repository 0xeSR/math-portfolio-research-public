module

public import Vu.StubbornFiniteNetCount
public import Vu.StubbornModerateSpread
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-! The eventual arithmetic conditions for the rounded normal scales, with
explicit constants independent of n and T. -/
namespace Vu.StubbornScaleConstants
open Finset Filter
open scoped BigOperators Topology
open Classical
open Vu.StubbornFiniteNet Vu.StubbornFiniteNetCount
open Vu.StubbornIntegerNetCount Vu.StubbornBoxes Vu.StubbornBoxNormalization
open Vu.StubbornModerateSpread
noncomputable section

def cutoff (n : ℕ) : ℝ := (n:ℝ)^90/(2:ℝ)^n

def moderateUpper (δ : ℝ) : ℝ := Real.sqrt (136/δ)

theorem cutoff_positive {n : ℕ} (hn : 0<n) : 0<cutoff n := by unfold cutoff; positivity

theorem eventually_basic_size (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, 1024≤n ∧ 2≤δ*(n:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  refine mem_atTop_sets.mpr ⟨max 1024 k,?_⟩
  intro n hn
  refine ⟨(le_max_left _ _).trans hn,?_⟩
  have hkn : (k:ℝ)≤n := by exact_mod_cast (le_max_right 1024 k).trans hn
  have hbound : 2≤(n:ℝ)*δ := (div_le_iff₀ hδ).mp (hk.le.trans hkn)
  simpa [mul_comm] using hbound

/-- The chosen cutoff eventually lies below ν/√n, from exponential
vanishing of n^91/2^n. -/
theorem eventually_cutoff_small (ν : ℝ) (hν : 0<ν) :
    ∀ᶠ n : ℕ in atTop, cutoff n ≤ ν/Real.sqrt n := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 91 (show (1:ℝ)<2 by norm_num)
  have he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^91/(2:ℝ)^n<ν := (tendsto_order.1 hlim).2 ν hν
  filter_upwards [he,eventually_ge_atTop (1:ℕ)] with n hsmall hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hspos : 0<Real.sqrt n := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt n≤(n:ℝ) := by
    apply le_of_sq_le_sq
    · rw [Real.sq_sqrt (by positivity)]
      nlinarith only [hn1,mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤(n:ℝ)-1 by linarith)]
    · positivity
  apply (le_div_iff₀ hspos).2
  calc
    cutoff n * √(n:ℝ) ≤ cutoff n*(n:ℝ) := mul_le_mul_of_nonneg_left hs (by unfold cutoff; positivity)
    _ = (n:ℝ)^91/(2:ℝ)^n := by unfold cutoff; rw [pow_succ]; ring
    _ ≤ ν := hsmall.le

/-- On the target dyadic scale range, eventual n≥1024 ensures every
rounding width and box normalization condition. -/
theorem scale_width_conditions {n : ℕ} (h T ν : ℝ) (hn : h^2=(n:ℝ)) (hh : 0<h)
    (hnlarge : 1024≤n) (hν : 0<ν) (hν1 : ν≤1) (hT : 0<T)
    (hlower : cutoff n≤T) (hupper : T≤2*ν/h) :
    1≤h ∧ T≤ν/16 ∧ T≤1 ∧ h/(2*ν)≤1/T ∧ 1/T≤(2:ℝ)^n/(n:ℝ)^90 := by
  have hnreal : (1024:ℝ)≤n := by exact_mod_cast hnlarge
  have hh32 : 32≤h := by nlinarith only [hn,hnreal,sq_nonneg (h-32),hh,mul_nonneg hh.le (show 0≤(32:ℝ) by norm_num)]
  have hs : T≤ν/16 := hupper.trans (by
    apply (div_le_div_iff₀ hh (by norm_num : (0:ℝ)<16)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hh32 hν.le])
  have hiLower : h/(2*ν)≤1/T := by
    have h := (le_div_iff₀ hh).mp hupper
    apply (div_le_div_iff₀ (by positivity) hT).mpr
    simpa [mul_comm] using h
  have hiUpper : 1/T≤(2:ℝ)^n/(n:ℝ)^90 := by
    have hnpos : (0:ℝ)<n := by linarith
    apply (div_le_div_iff₀ hT (pow_pos hnpos _)).mpr
    unfold cutoff at hlower
    simpa [mul_comm] using (div_le_iff₀ (show (0:ℝ)<2^n by positivity)).mp hlower
  exact ⟨by linarith, hs, by linarith, hiLower, hiUpper⟩

lemma floor_spread_eventual {n : ℕ} (δ : ℝ) (hδ : 0<δ) (hsize : 2≤δ*n) :
    2*(δ/4)*(n:ℝ)≤(⌊δ*(n:ℝ)⌋₊:ℝ) := by
  have hf := Nat.lt_floor_add_one (δ*(n:ℝ))
  linarith

/-- A coarse uniform center count 128^n suffices to pay the integer-center
union at arbitrary fixed exponential accuracy. -/
theorem center_count_exponential {n : ℕ} (T : ℝ) (hn : 0<n) (hT : 0<T)
    (hlower : cutoff n≤T) : ((centerSet n T).card:ℝ)≤128^n := by
  have hnpos : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hpow : (1:ℝ)≤(n:ℝ)^90 := one_le_pow₀ hn1
  have hi : 1/T≤(2:ℝ)^n/(n:ℝ)^90 := by
    apply (div_le_div_iff₀ hT (pow_pos hnpos _)).mpr
    unfold cutoff at hlower
    simpa [mul_comm] using (div_le_iff₀ (show (0:ℝ)<2^n by positivity)).mp hlower
  have hi' : 1/T≤(2:ℝ)^n := hi.trans (div_le_self (by positivity) hpow)
  have hnd : (n:ℝ)≤(2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have hc := centerSet_card n T hT
  calc
    _ ≤ 16*(n:ℝ)/T+3 := hc
    _ ≤ 16*((2:ℝ)^n)*((2:ℝ)^n)+3 := by
      have hmul : (n:ℝ)*(1/T)≤(2:ℝ)^n*(2:ℝ)^n :=
        mul_le_mul hnd hi' (by positivity) (by positivity)
      rw [show 16*(n:ℝ)/T = 16*((n:ℝ)*(1/T)) by ring, mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hmul (by norm_num)) _
    _ = 16*(4:ℝ)^n+3 := by
      rw [mul_assoc,← mul_pow]
      norm_num
    _ ≤ 32*(4:ℝ)^n := by linarith [one_le_pow₀ (show (1:ℝ)≤4 by norm_num) (n:=n)]
    _ ≤ (32:ℝ)^n*(4:ℝ)^n := mul_le_mul_of_nonneg_right
      ((show (32:ℝ)≤32^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hn)) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- Actual occupied box points have a moderate spread block with explicit
fixed parameters δ/4, ν/4, U=sqrt(136/δ), and N=1/T. -/
theorem occupied_box_moderate_spread {n : ℕ} (h T ν L δ : ℝ)
    (hν : 0<ν) (hν1 : ν≤1) (hδ : 0<δ) (hT : 0<T) (hTs : T≤ν/16)
    (hn : h^2=(n:ℝ)) (hsize : 2≤δ*n)
    (q : Fin n → ℤ) (hq : q∈(finiteNet n h T ν L ⌊δ*(n:ℝ)⌋₊).image (boxIndex (netWidth ν T)))
    (z : Fin n → ℝ) (hz : z∈intervalBox (boxLo (netWidth ν T) q)
      (fun i => boxLo (netWidth ν T) q i+netWidth ν T)) :
    ∃ S : Finset (Fin n), (δ/4)*n≤(S.card:ℝ) ∧
      ∀ i∈S, (ν/4)*(1/T)≤|z i| ∧ |z i|≤moderateUpper δ*(1/T) := by
  have hbox := finiteNet_box_geometry h T ν L ⌊δ*(n:ℝ)⌋₊ hν hν1 hT hTs hn q hq z hz
  have hnorm : ∑ i, (z i)^2≤34*(1/T)^2*n := by convert hbox.1 using 1; ring
  have hfloor := floor_spread_eventual δ hδ hsize
  have hspread : 2*(δ/4)*(n:ℝ)≤((univ.filter (fun i : Fin n => (ν/4)*(1/T)≤|z i|)).card:ℝ) := by
    have hcast : (⌊δ*(n:ℝ)⌋₊:ℝ)≤((univ.filter (fun i : Fin n => ν/(4*T)≤|z i|)).card:ℝ) := by
      exact_mod_cast hbox.2.le
    rw [show (ν/4)*(1/T)=ν/(4*T) by ring]
    exact hfloor.trans hcast
  have hU : 0<moderateUpper δ := by unfold moderateUpper; exact Real.sqrt_pos.2 (by positivity)
  have hC : 34≤(δ/4)*(moderateUpper δ)^2 := by
    unfold moderateUpper
    rw [Real.sq_sqrt (by positivity : 0≤136/δ)]
    have he : (δ/4)*(136/δ)=34 := by field_simp [hδ.ne'] <;> ring
    rw [he]
  exact moderate_subset z (1/T) (moderateUpper δ) (ν/4) (δ/4) 34
    (by positivity) hU (by positivity) hC hnorm hspread

#print axioms eventually_basic_size
#print axioms eventually_cutoff_small
#print axioms scale_width_conditions
#print axioms center_count_exponential
#print axioms occupied_box_moderate_spread
end
end Vu.StubbornScaleConstants
