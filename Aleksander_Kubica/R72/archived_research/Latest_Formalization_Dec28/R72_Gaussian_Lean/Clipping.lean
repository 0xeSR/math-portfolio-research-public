import Std
set_option autoImplicit false
namespace R72Clipping

/-- Binary branch histories represented by their centered high-gain count:
+1 for each high branch, -1 for low. -/
def deviations : Nat → List Int
| 0 => [0]
| n+1 => (deviations n).map (·+1) ++ (deviations n).map (·-1)

def sumSquares : List Int → Int
| [] => 0
| x::xs => x*x+sumSquares xs

theorem dev_length (n : Nat) : (deviations n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [deviations,ih,Nat.pow_succ,Nat.mul_two]

theorem sum_sq_append (xs ys : List Int) :
    sumSquares (xs++ys)=sumSquares xs+sumSquares ys := by
  induction xs with
  | nil => simp [sumSquares]
  | cons x xs ih => simp [sumSquares,ih,Int.add_assoc]

theorem square_pair (x : Int) :
    (x+1)*(x+1)+(x-1)*(x-1)=2*(x*x)+2 := by
  simp [Int.sub_eq_add_neg,Int.mul_add,Int.add_mul,Int.two_mul,
    Int.add_assoc,Int.add_comm,Int.add_left_comm] <;> omega

theorem shifted_squares (xs : List Int) :
    sumSquares (xs.map (·+1))+sumSquares (xs.map (·-1)) =
      2*sumSquares xs+2*(xs.length : Int) := by
  induction xs with
  | nil => simp [sumSquares]
  | cons x xs ih =>
    simp only [List.map_cons,sumSquares,List.length_cons,Int.natCast_succ]
    calc
      (x+1)*(x+1)+sumSquares (xs.map (·+1))+
        ((x-1)*(x-1)+sumSquares (xs.map (·-1))) =
        ((x+1)*(x+1)+(x-1)*(x-1))+
        (sumSquares (xs.map (·+1))+sumSquares (xs.map (·-1))) := by ac_rfl
      _ = _ := by rw [square_pair,ih]; simp [Int.mul_add,Int.add_assoc,Int.add_comm,Int.add_left_comm]

/-- Exact centered second moment of the uniform binary cap-splitting tree. -/
theorem dev_second_moment (n : Nat) :
    sumSquares (deviations n)=(n:Int)*(2:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [deviations,sum_sq_append,shifted_squares,ih,dev_length]
    simp [Int.pow_succ,Int.add_mul,
      Int.mul_comm,Int.mul_left_comm]

def poorCount (r : Nat) : List Int → Int
| [] => 0
| x::xs => (if 2*x< -(r:Int) then 1 else 0)+poorCount r xs

/-- If a leaf has fewer than r/4 high steps, its centered score is
x=2k-r with 2x< -r. Its square controls the indicator for that leaf. -/
theorem poor_point (r : Nat) (x : Int) :
    (r:Int)*(r:Int)*(if 2*x< -(r:Int) then 1 else 0)≤4*(x*x) := by
  by_cases h : 2*x< -(r:Int)
  · have hp : 0≤-(2*x) := by omega
    have hr : (r:Int)≤-(2*x) := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hr (show 0≤(r:Int) by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right hr hp
    have h3 := Int.le_trans h1 h2
    simp only [if_pos h,Int.mul_one]
    rw [Int.neg_mul_neg] at h3
    have h4 : (2*x)*(2*x)=4*(x*x) := by
      calc
        (2*x)*(2*x) = (2*2)*(x*x) := by ac_rfl
        _ = _ := rfl
    rwa [h4] at h3
  · simp only [if_neg h,Int.mul_zero]
    have hs : 0≤x*x := by simpa [Int.pow_succ] using Int.sq_nonneg x
    exact Int.mul_nonneg (by omega) hs

theorem poor_bound_list (r : Nat) (xs : List Int) :
    (r:Int)*(r:Int)*poorCount r xs ≤4*sumSquares xs := by
  induction xs with
  | nil => simp [poorCount,sumSquares]
  | cons x xs ih =>
    have H := Int.add_le_add (poor_point r x) ih
    simpa [poorCount,sumSquares,Int.mul_add] using H

/-- Chebyshev bound for total poor cap mass: for a depth r binary splitting
tree, r * number of leaves with fewer than r/4 highs is at most 4*2^r.
The cap of each leaf is exactly 2^{-r}; this is a finite integer certificate. -/
theorem poor_cap (r : Nat) (hr : 0<r) :
    (r:Int)*poorCount r (deviations r) ≤ 4*(2:Int)^r := by
  have H := poor_bound_list r (deviations r)
  rw [dev_second_moment] at H
  have H' : (r:Int)*((r:Int)*poorCount r (deviations r))≤(r:Int)*(4*(2:Int)^r) := by
    simpa [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H
  exact Int.le_of_mul_le_mul_left H' (by omega)

/-- Integer proxy for log relative trace. High branch multiplies the
exponent by g, low loses l; natural subtraction clips at zero. -/
def traceExponent (g l : Nat) : Nat→List Bool→Nat
| u,[] => u
| u,h::xs => traceExponent g l (if h then g*u else u-l) xs

def highCount : List Bool→Nat
| [] => 0
| h::xs => (if h then 1 else 0)+highCount xs

theorem trace_budget (g l u : Nat) (hg : 1≤g) (xs : List Bool) :
    g^highCount xs*u ≤ traceExponent g l u xs+g^highCount xs*l*xs.length := by
  induction xs generalizing u with
  | nil => simp [highCount,traceExponent]
  | cons h xs ih =>
    cases h with
    | false =>
      have H := ih (u-l)
      have H1 := Nat.mul_le_mul_left (g^highCount xs) (show u≤u-l+l by omega)
      have H2 := Nat.add_le_add_right H (g^highCount xs*l)
      have H3 : g^highCount xs*u ≤
          traceExponent g l (u-l) xs+g^highCount xs*l*xs.length+g^highCount xs*l := by
        exact Nat.le_trans (by simpa [Nat.mul_add] using H1) H2
      simpa [highCount,traceExponent,Nat.mul_succ,Nat.add_assoc] using H3
    | true =>
      have H := ih (g*u)
      have H0 := Nat.mul_le_mul_right (g^highCount xs*l*xs.length) hg
      have H1 : g^highCount xs*l*xs.length≤g^(1+highCount xs)*l*(xs.length+1) := by
        have h2 := Nat.mul_le_mul_left (g^(1+highCount xs)*l) (Nat.le_succ xs.length)
        exact Nat.le_trans (by simpa [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H0) h2
      have H2 := Nat.le_trans H (Nat.add_le_add_left H1 (traceExponent g l (g*u) xs))
      simpa [traceExponent,highCount,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H2

/-- Any path with sufficiently many high branches must cross the terminal
target by its final exponent, even after all low-branch losses. -/
theorem terminal_if_budget (g l u goal : Nat) (hg : 1≤g) (xs : List Bool)
    (h : goal+g^highCount xs*l*xs.length≤g^highCount xs*u) :
    goal≤traceExponent g l u xs := by
  have H := trace_budget g l u hg xs
  omega

def branchWords : Nat → List (List Bool)
| 0 => [[]]
| n+1 => (branchWords n).map (true::·) ++ (branchWords n).map (false::·)

def wordScore : List Bool → Int
| [] => 0
| h::xs => (if h then 1 else -1)+wordScore xs

theorem score_formula (xs : List Bool) :
    wordScore xs=2*(highCount xs:Int)-(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    cases h <;> simp [wordScore,highCount,ih,Int.mul_add] <;> omega

theorem scores_all_words (n : Nat) : (branchWords n).map wordScore=deviations n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [branchWords,List.map_append,List.map_map,deviations,←ih]
    congr 1 <;> apply List.map_congr_left <;> intro x hx
    · simp [wordScore,Int.add_comm]
    · simp [wordScore,Int.sub_eq_add_neg,Int.add_comm]

theorem branch_length (n : Nat) (xs : List Bool) (h : xs∈branchWords n) :
    xs.length=n := by
  induction n generalizing xs with
  | zero => simp [branchWords] at h; subst xs; rfl
  | succ n ih =>
    simp only [branchWords,List.mem_append,List.mem_map] at h
    rcases h with h|h <;> rcases h with ⟨w,hw,rfl⟩ <;> simp [ih w hw]

def poorWords (r : Nat) : List (List Bool) → Int
| [] => 0
| xs::xss => (if 4*highCount xs<r then 1 else 0)+poorWords r xss

theorem poor_words_identity (r : Nat) (xss : List (List Bool))
    (h : ∀ xs∈xss, xs.length=r) :
    poorWords r xss=poorCount r (xss.map wordScore) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    have H : 4*highCount xs<r ↔ 2*wordScore xs< -(r:Int) := by
      rw [score_formula,h xs (by simp)]
      omega
    simp only [poorWords,List.map_cons,poorCount,H]
    rw [ih (fun w hw=>h w (by simp [hw]))]

theorem poor_branch_cap (r : Nat) (hr : 0<r) :
    (r:Int)*poorWords r (branchWords r)≤4*(2:Int)^r := by
  rw [poor_words_identity r _ (fun xs h=>branch_length r xs h),scores_all_words]
  exact poor_cap r hr

theorem terminal_high_count (g l u goal r h0 : Nat) (hg : 1≤g)
    (hU : l*r≤u) (hG : goal≤g^h0*(u-l*r))
    (xs : List Bool) (hR : xs.length=r) (hH : h0≤highCount xs) :
    goal≤traceExponent g l u xs := by
  have H := Nat.pow_le_pow_right (show 0<g by omega) hH
  have H1 := Nat.mul_le_mul_right (u-l*r) H
  have H2 := Nat.le_trans hG H1
  have H3 := Nat.add_le_add_right H2 (g^highCount xs*(l*r))
  have h : g^highCount xs*(u-l*r)+g^highCount xs*(l*r)=g^highCount xs*u := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hU]
  rw [h] at H3
  apply terminal_if_budget g l u goal hg xs
  simpa [hR,Nat.mul_assoc] using H3

/-- A depth-r equal-cap clipping tree satisfies the exact poor-leaf bound,
while every path with at least h0 gains reaches the supplied target. This
is the complete discrete part of the comparison-only prefix resolver. -/
theorem discrete_clipping (g l u goal r h0 : Nat) (hg : 1≤g) (hr : 0<r)
    (hU : l*r≤u) (hG : goal≤g^h0*(u-l*r)) :
    (r:Int)*poorWords r (branchWords r)≤4*(2:Int)^r ∧
    (∀ xs∈branchWords r, h0≤highCount xs → goal≤traceExponent g l u xs) := by
  exact ⟨poor_branch_cap r hr,fun xs hx hh =>
    terminal_high_count g l u goal r h0 hg hU hG xs (branch_length r xs hx) hh⟩

end R72Clipping
