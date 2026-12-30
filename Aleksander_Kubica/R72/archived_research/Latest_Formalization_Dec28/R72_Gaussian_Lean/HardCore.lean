import Std
set_option autoImplicit false
namespace R72HardCore

/-- Weighted partition of a path with Boolean availability and two-site exclusion.
Each zero receives weight b; each occupied site receives weight a.
The cooldown c counts positions on which occupancy is prohibited. -/
def Z (a b : Nat) : List Bool → Nat → Nat
| [], _ => 1
| ok :: tail, c =>
  b * Z a b tail (c-1) +
    (if ok && c == 0 then a * Z a b tail 2 else 0)

theorem Z_nil (a b c : Nat) : Z a b [] c = 1 := rfl

theorem Z_cooldown (a b : Nat) (xs : List Bool) (c d : Nat) (h : c ≤ d) :
    Z a b xs d ≤ Z a b xs c := by
  induction xs generalizing c d with
  | nil => simp [Z]
  | cons ok tail ih =>
    have hs : Z a b tail (d-1) ≤ Z a b tail (c-1) := ih _ _ (by omega)
    have hm := Nat.mul_le_mul_left b hs
    by_cases hd : d = 0
    · have hc : c = 0 := by omega
      simp [hd,hc]
    · cases ok <;> simp [Z, hd] at *
      · exact hm
      · by_cases hc : c = 0
        · have h0 := Nat.mul_le_mul_left b (ih 0 (d-1) (Nat.zero_le _))
          simp [hc]
          omega
        · simpa [hc] using hm

theorem Z_zero_ge (a b : Nat) (xs : List Bool) (c : Nat) :
    Z a b xs c ≤ Z a b xs 0 := Z_cooldown a b xs 0 c (Nat.zero_le _)

/-- Exact partition constrained to include each site whose second Boolean is true. -/
def F (a b : Nat) : List (Bool × Bool) → Nat → Nat
| [], _ => 1
| (ok, force) :: tail, c =>
  (if force then 0 else b * F a b tail (c-1)) +
    (if ok && c == 0 then a * F a b tail 2 else 0)

def reqs : List (Bool × Bool) → Nat
| [] => 0
| (_,force) :: tail => (if force then 1 else 0) + reqs tail

/-- Joint inclusion upper bound P(S subset occupied) ≤ (a/(a+b))^|S|,
proved as integer partition cross multiplication, including zero denominator. -/
theorem joint_inclusion (a b : Nat) (xs : List (Bool × Bool)) (c : Nat) :
    (a+b)^reqs xs * F a b xs c ≤ a^reqs xs * Z a b (xs.map Prod.fst) c := by
  induction xs generalizing c with
  | nil => simp [reqs,F,Z]
  | cons h tail ih =>
    rcases h with ⟨ok,force⟩
    cases force <;> cases ok <;> by_cases hc : c = 0
    all_goals simp [reqs,F,Z,hc,Nat.add_mul,Nat.mul_add,Nat.pow_succ, Nat.pow_add]
    all_goals first
      | exact Nat.mul_le_mul_left b (ih _)
      | exact Nat.zero_le _
      | simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Nat.mul_le_mul_left b (ih _)
      | skip
    · have h1 := Nat.mul_le_mul_left b (ih 0)
      have h2 := Nat.mul_le_mul_left a (ih 2)
      have hsum := Nat.add_le_add h1 h2
      simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hsum
    · have h2 := Nat.mul_le_mul_left (a+b) (Nat.mul_le_mul_left a (ih 2))
      have hd := Nat.mul_le_mul_left b (Z_zero_ge a b (tail.map Prod.fst) 2)
      have hd' := Nat.add_le_add_left hd (a * Z a b (tail.map Prod.fst) 2)
      have hm := Nat.mul_le_mul_left (a ^ reqs tail * a) hd'
      have h := Nat.le_trans h2 (show (a+b)*(a*(a^reqs tail * Z a b (tail.map Prod.fst) 2)) ≤
        (a^reqs tail*a)*(a*Z a b (tail.map Prod.fst) 2+b*Z a b (tail.map Prod.fst) 0) by
          simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_mul,Nat.mul_add,Nat.add_comm] using hm)
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_mul,Nat.mul_add,Nat.add_comm] using h

theorem Z_pos (a b : Nat) (hb : 0 < b) (xs : List Bool) (c : Nat) :
    0 < Z a b xs c := by
  induction xs generalizing c with
  | nil => simp [Z]
  | cons ok tail ih =>
    have h := Nat.mul_pos hb (ih (c-1))
    simp only [Z]
    omega

theorem cooldown_step (a b : Nat) (xs : List Bool) :
    b * Z a b xs 0 ≤ (a+b) * Z a b xs 1 := by
  cases xs with
  | nil => simp [Z]
  | cons ok tail =>
    cases ok <;> simp [Z,Nat.mul_add,Nat.add_mul]
    · have h := Nat.mul_le_mul_left b (Nat.mul_le_mul_left a (Z_zero_ge a b tail 2))
      simpa [Nat.add_comm,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
        Nat.add_le_add_left h (b*b*Z a b tail 0)

theorem cooldown_second (a b : Nat) (xs : List Bool) :
    b * Z a b xs 1 ≤ (a+b) * Z a b xs 2 := by
  cases xs with
  | nil => simp [Z]
  | cons ok tail =>
    have h := Nat.mul_le_mul_left b (cooldown_step a b tail)
    simpa [Z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem two_site_cost (a b : Nat) (xs : List Bool) :
    b*b * Z a b xs 0 ≤ (a+b)*(a+b) * Z a b xs 2 := by
  have h1 := Nat.mul_le_mul_left b (cooldown_step a b xs)
  have h2 := Nat.mul_le_mul_left (a+b) (cooldown_second a b xs)
  have h3 : b*((a+b)*Z a b xs 1) ≤ (a+b)*((a+b)*Z a b xs 2) := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h2
  simpa [Nat.mul_assoc] using Nat.le_trans h1 h3

/-- For an available site with no preceding occupancy, the exact lower bound
on its conditional inclusion is a*b^2 / [a*b^2 + b*(a+b)^2].
Together with the upper bound a/(a+b), this sandwiches the inclusion
within second order of the independent Bernoulli model. -/
theorem conditional_lower (a b : Nat) (xs : List Bool) :
    a*b*b * Z a b (true::xs) 0 ≤
    (a*b*b+b*(a+b)*(a+b)) * (a*Z a b xs 2) := by
  have h := Nat.mul_le_mul_left (a*b) (two_site_cost a b xs)
  have h' := Nat.add_le_add_left h (a*b*b*(a*Z a b xs 2))
  simpa [Z,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm] using h'

theorem conditional_upper (a b : Nat) (xs : List Bool) :
    (a+b) * (a*Z a b xs 2) ≤ a * Z a b (true::xs) 0 := by
  have h := Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (Z_zero_ge a b xs 2))
  simpa [Z,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm] using
    Nat.add_le_add_left h (a*(a*Z a b xs 2))

/-- Cross-multiplied second-order difference from an independent Bernoulli
with occupation a/(a+b). When b>0, the additive error is ≤2(a/b)^2.
This is uniform in the path length and every future frozen availability mask. -/
theorem conditional_second_order (a b : Nat) (xs : List Bool) :
    (b*b) * a * Z a b (true::xs) 0 ≤
    (b*b)*(a+b)*(a*Z a b xs 2) +
      2*a*a*(a+b)*Z a b (true::xs) 0 := by
  let T := Z a b xs 0
  let U := Z a b xs 2
  let X := b*T+a*U
  have h0 : U≤T := Z_zero_ge a b xs 2
  have h1 : b*b*T ≤ (a+b)*(a+b)*U := two_site_cost a b xs
  have h2 := Nat.mul_le_mul_left (a*b) h1
  have h3 : b*U ≤ X := by
    have h := Nat.mul_le_mul_left b h0
    unfold X
    omega
  have h4 := Nat.mul_le_mul_left (a*a*(a+b+b)) h3
  have h5 : a+b+b≤2*(a+b) := by omega
  have h6 := Nat.mul_le_mul_right X (Nat.mul_le_mul_left (a*a) h5)
  have h7 : a*a*(a+b+b)*X ≤ 2*a*a*(a+b)*X := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h6
  change (b*b)*a*X ≤ (b*b)*(a+b)*(a*U)+2*a*a*(a+b)*X
  have h8 : b*b*a*X ≤ b*b*(a+b)*(a*U)+a*a*(a+b+b)*(b*U) := by
    have hh := Nat.add_le_add_left h2 (b*b*a*(a*U))
    simpa [X,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
  exact Nat.le_trans h8 (Nat.add_le_add_left (Nat.le_trans h4 h7) _)

end R72HardCore
