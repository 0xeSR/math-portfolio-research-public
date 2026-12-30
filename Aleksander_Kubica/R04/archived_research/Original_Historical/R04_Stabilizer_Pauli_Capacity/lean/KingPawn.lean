import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
open Finset
open scoped BigOperators
namespace LedgerKingPawn
def pawnCount (n : Nat) : Nat := (List.range 5 |>.filter (fun i=>n.testBit (i+1))).length
def qualified (n : Nat) : Bool := if n.testBit 0 then decide (2 ≤ pawnCount n) else decide (4 ≤ pawnCount n)
def minimalQualified (n : Nat) : Bool := qualified n && (List.range 6).all (fun i => !n.testBit i || !qualified (n-2^i))
theorem qualified_selfdual : ∀ n : Fin 64, qualified n.val = !(qualified (63-n.val)) := by decide
theorem fifteen_minimal : ((List.range 64).filter minimalQualified).length=15 := by decide
theorem ten_king_pairs : ((List.range 64).filter (fun n=>minimalQualified n && n.testBit 0)).length=10 := by decide
theorem five_four_pawn : ((List.range 64).filter (fun n=>minimalQualified n && !n.testBit 0)).length=5 := by decide
theorem patterns_probability : (15*(1/29)+14/29:ℚ)=1 := by norm_num
theorem two_way_rate : ((10*3+5*4)/29:ℚ)=50/29 := by norm_num
theorem collision_marginal_lower (a : Fin 4→ℝ) (h : ∑ i,a i=1) :
    1/4 ≤ ∑ i,(a i)^2 := by
  rw [Fin.sum_univ_four] at h ⊢
  nlinarith [sq_nonneg (a 0-1/4),sq_nonneg (a 1-1/4),sq_nonneg (a 2-1/4),sq_nonneg (a 3-1/4)]
theorem one_match_impossible (m : Fin 5→Fin 4→ℝ)
    (hm : ∀ i,∑ a,m i a=1)
    (hupper : ∑ i,∑ a,(m i a)^2 ≤ 1) : False := by
  have h : ∑ _i : Fin 5,(1/4:ℝ) ≤ ∑ i,∑ a,(m i a)^2 :=
    Finset.sum_le_sum fun i _=>collision_marginal_lower (m i) (hm i)
  norm_num at h
  linarith
theorem css_rank_deficit (r D good : ℝ) (hD : r≤D) (hg : good = 15*r-D) :
    (good-14*r)/29 ≤ 0 := by linarith
theorem strict_css_mix : (51/100*(14/15)-49/100:ℚ) = -14/1000 := by norm_num
theorem majority_threshold (a : ℝ) (ha : a ≤ 10/19) :
    a*(9/10)-(1-a) ≤ 0 := by linarith
theorem prior_rate_denominator : 29*4*1256=145696 := by decide
theorem rare_input_positive (e H L : ℝ) (he : 0<e) (hL : 0<L)
    (hH : 16*e*L ≤ H) : 0 < (H-15*e*L)/29 := by
  have hp := mul_pos he hL
  nlinarith
theorem robust_input_positive (e H L : ℝ) (_he : 0<e) (_hL : 0<L)
    (hH : 26*e*L ≤ H) :
    (1/100)*e*L ≤ (2*(51/100)-1)*H-(51/100)*e*L := by linarith
def shareMarginal {T : Type*} [Fintype T] (p : T→ℝ) (f : T→Fin 4) (a : Fin 4) : ℝ :=
  ∑ x,if f x=a then p x else 0
theorem match_factor {T : Type*} [Fintype T] (p q : T→ℝ) (f : T→Fin 4) :
    ∑ x,∑ y,p x*q y*(if f x=f y then 1 else 0) =
    ∑ a,shareMarginal p f a*shareMarginal q f a := by
  classical
  have h (x y : T) : p x*q y*(if f x=f y then 1 else 0) =
      ∑ a : Fin 4,(if f x=a then p x else 0)*(if f y=a then q y else 0) := by
    simp_rw [ite_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp [eq_comm]
  simp_rw [h,shareMarginal,Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ x,∑ a,∑ y,(if f x=a then p x else 0)*(if f y=a then q y else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm
theorem share_marginal_total {T : Type*} [Fintype T] (p : T→ℝ) (f : T→Fin 4)
    (hp : ∑ x,p x=1) : ∑ a,shareMarginal p f a=1 := by
  unfold shareMarginal
  rw [Finset.sum_comm]
  simp [hp]
theorem collision_distribution_impossible {T : Type*} [Fintype T] (p q : T→ℝ)
    (f : Fin 5→T→Fin 4)
    (hp : ∑ x,p x=1) (hq : ∑ x,q x=1)
    (hpn : ∀ x,0≤p x) (hqn : ∀ y,0≤q y)
    (heq : ∀ i a, shareMarginal p (f i) a = shareMarginal q (f i) a)
    (hmatch : ∀ x y,0<p x*q y → ∑ i,(if f i x=f i y then (1:ℝ) else 0) ≤ 1) : False := by
  classical
  let m := fun i a => shareMarginal p (f i) a
  have hm : ∀ i,∑ a,m i a=1 := fun i => share_marginal_total p (f i) hp
  apply one_match_impossible m hm
  have h1 : ∑ i,∑ a,(m i a)^2 = ∑ i,∑ x,∑ y,p x*q y*(if f i x=f i y then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [match_factor p q (f i)]
    apply Finset.sum_congr rfl
    intro a _
    dsimp [m]
    rw [←heq i a,pow_two]
  rw [h1,Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i y =>
    p _*q y*(if f i _=f i y then 1 else 0)),←Finset.mul_sum]
  have h2 : ∀ x y,p x*q y*(∑ i,if f i x=f i y then (1:ℝ) else 0) ≤ p x*q y := by
    intro x y
    by_cases h : 0<p x*q y
    · calc
        _ ≤ p x*q y*1 := mul_le_mul_of_nonneg_left (hmatch x y h) h.le
        _ = _ := mul_one _
    · have hz : p x*q y=0 := le_antisymm (le_of_not_gt h) (mul_nonneg (hpn x) (hqn y))
      simp [hz]
  calc
    _ ≤ ∑ x,∑ y,p x*q y := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h2 x y
    _ = 1 := by simp_rw [←Finset.mul_sum];rw [hq];simpa using hp
noncomputable def binaryEntropyNat (e : ℝ) : ℝ :=
  -e*Real.log e-(1-e)*Real.log (1-e)
theorem rare_entropy16 :
    let e : ℝ := (15^16)⁻¹
    16*e*Real.log 15 ≤ binaryEntropyNat e := by
  dsimp
  let e : ℝ := (15^16)⁻¹
  have he : 0<e := by norm_num [e]
  have he1 : e<1 := by norm_num [e]
  have hl : Real.log e = -16*Real.log 15 := by
    dsimp [e]
    rw [Real.log_inv,Real.log_pow]
    norm_num
  have hn : Real.log (1-e)≤0 := Real.log_nonpos (by linarith) (by linarith)
  have hm := mul_nonneg (show 0≤1-e by linarith) (neg_nonneg.mpr hn)
  change 16*e*Real.log 15 ≤ binaryEntropyNat e
  unfold binaryEntropyNat
  rw [hl]
  nlinarith
theorem rare_entropy26 :
    let e : ℝ := (15^26)⁻¹
    26*e*Real.log 15 ≤ binaryEntropyNat e := by
  dsimp
  let e : ℝ := (15^26)⁻¹
  have he : 0<e := by norm_num [e]
  have he1 : e<1 := by norm_num [e]
  have hl : Real.log e = -26*Real.log 15 := by
    dsimp [e]
    rw [Real.log_inv,Real.log_pow]
    norm_num
  have hn : Real.log (1-e)≤0 := Real.log_nonpos (by linarith) (by linarith)
  have hm := mul_nonneg (show 0≤1-e by linarith) (neg_nonneg.mpr hn)
  change 26*e*Real.log 15 ≤ binaryEntropyNat e
  unfold binaryEntropyNat
  rw [hl]
  nlinarith
theorem robust_walsh_floor (g η : ℝ) (hη : 0<η) (hη1 : η < 1/1001)
    (hg : g=0 ∨ 1/500≤|g|) :
    η ≤ |(1-η)*g+η| := by
  rcases hg with rfl|hg
  · simp [abs_of_pos hη]
  · have h1 := abs_add_le ((1-η)*g+η) (-η)
    rw [add_neg_cancel_right,abs_neg,abs_of_pos hη,abs_mul,abs_of_nonneg (by linarith : 0≤1-η)] at h1
    have h2 := mul_le_mul_of_nonneg_left hg (show 0≤1-η by linarith)
    nlinarith
#print axioms rare_entropy16
#print axioms rare_entropy26
#print axioms robust_walsh_floor
#print axioms match_factor
#print axioms share_marginal_total
#print axioms collision_distribution_impossible
#print axioms qualified_selfdual
#print axioms fifteen_minimal
#print axioms ten_king_pairs
#print axioms five_four_pawn
#print axioms patterns_probability
#print axioms two_way_rate
#print axioms collision_marginal_lower
#print axioms one_match_impossible
#print axioms css_rank_deficit
#print axioms strict_css_mix
#print axioms majority_threshold
#print axioms prior_rate_denominator
#print axioms rare_input_positive
#print axioms robust_input_positive
end LedgerKingPawn
