import LPLineCore
namespace LPLine
open Finset
noncomputable section
open Classical
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Index (I J : Type*) := I ⊕ J
abbrev AMat (I J : Type*) := J → I → ℝ

def dot (x y : V I) := ∑ i,x i*y i

def slack (A : AMat I J) (b : V J) (k : Index I J) (x : V I) : ℝ :=
  match k with | Sum.inl i => x i | Sum.inr j => b j-dot (A j) x

def feasible (A : AMat I J) (b : V J) := {x : V I | ∀ k, 0≤slack A b k x}

theorem slack_affine (A : AMat I J) (b : V J) (k : Index I J) :
    affineOnLines (slack A b k) := by
  intro l x y
  cases k with
  | inl i => rfl
  | inr j =>
    simp only [slack,dot,mix]
    have he : (∑ i,A j i*((1-l)*x i+l*y i)) =
        (1-l)*(∑i,A j i*x i)+l*(∑i,A j i*y i) := by
      simp_rw [mul_add,sum_add_distrib,mul_left_comm (A j _),←mul_sum]
    rw [he]
    ring

theorem dot_affine (c : V I) : affineOnLines (dot c) := by
  intro l x y
  simp only [dot,mix]
  simp_rw [mul_add,sum_add_distrib,mul_left_comm (c _),←mul_sum]

def unit (i : I) : V I := fun j => if j=i then 1 else 0

def bdir (A : AMat I J) (k : Index I J) : V J :=
  match k with | Sum.inl i => fun j => A j i | Sum.inr j => unit j

def shiftX (k : Index I J) (t : ℝ) (x : V I) : V I :=
  match k with | Sum.inl i => fun a => x a+t*unit i a | Sum.inr _ => x

theorem shiftX_cancel (k : Index I J) (t : ℝ) (x : V I) :
    shiftX k (-t) (shiftX k t x) = x := by
  cases k <;> ext i <;> simp [shiftX] <;> ring

theorem slack_shift (A : AMat I J) (b : V J) (k l : Index I J) (t : ℝ) (x : V I) :
    slack A (b+t•bdir A k) l (shiftX k t x) = slack A b l x+(if l=k then t else 0) := by
  cases k with
  | inl i =>
    cases l with
    | inl a => by_cases h : a=i <;> simp [slack,shiftX,unit,h]
    | inr j =>
      simp only [slack,bdir,Pi.add_apply,Pi.smul_apply,smul_eq_mul,shiftX,Sum.inr_ne_inl,if_false,add_zero,dot]
      rw [show (∑ a:I,A j a*(x a+t*unit i a))=∑ a,A j a*x a + t*A j i by
        simp_rw [mul_add,sum_add_distrib,mul_left_comm (A j _),←mul_sum]
        congr 1
        simp [unit,mul_ite]]
      ring
  | inr j =>
    cases l with
    | inl i => simp [slack,shiftX]
    | inr a =>
      by_cases h : a=j <;> simp [slack,shiftX,bdir,unit,h] <;> ring

theorem obj_shift (c : V I) (k : Index I J) (t : ℝ) (x : V I) :
    dot c (shiftX k t x)=dot c x + (match k with | Sum.inl i => t*c i | Sum.inr _ => 0) := by
  cases k with
  | inl i =>
    simp only [dot,shiftX]
    simp_rw [mul_add,sum_add_distrib,mul_left_comm (c _),←mul_sum]
    congr 1
    simp [unit,mul_ite]
  | inr j => simp [shiftX]

theorem translate_opt (A : AMat I J) (b : V J) (c : V I) (k : Index I J) (t : ℝ) (x : V I)
    (hx : uniqueOpt (feasible A (b+t•bdir A k)) (dot c) (shiftX k t x)) :
    uniqueOpt (moveFeas (slack A b) k t) (dot c) x := by
  constructor
  · refine ⟨?_,?_⟩
    · intro i; rw [←slack_shift A b k i t x]; exact hx.1.1 i
    · intro y hy
      have he : shiftX k t y ∈ feasible A (b+t•bdir A k) := by intro i; rw [slack_shift]; exact hy i
      have hle := hx.1.2 _ he
      rw [obj_shift,obj_shift] at hle
      linarith
  · intro y hy hobj
    have he : shiftX k t y∈feasible A (b+t•bdir A k) := by intro i; rw [slack_shift]; exact hy i
    have h := hx.2 _ he (by rw [obj_shift,obj_shift,hobj])
    have hh := congrArg (shiftX k (-t)) h
    simpa only [shiftX_cancel] using hh

/-- Positive source variable/slack small-margins are p-diameter tubes on their exact
right-hand-side lines (raw parameter t), without conditioning on the type. -/
theorem primal_line (A : AMat I J) (b : V J) (c : V I) (k : Index I J) {s t p : ℝ} (hst:s≤t)
    (x y : V I)
    (hx : uniqueOpt (feasible A (b+s•bdir A k)) (dot c) x)
    (hy : uniqueOpt (feasible A (b+t•bdir A k)) (dot c) y)
    (hp : 0<slack A (b+s•bdir A k) k x)
    (hpy : slack A (b+t•bdir A k) k y≤p) :
    t-s≤p := by
  let x' := shiftX k (-s) x
  let y' := shiftX k (-t) y
  have hxx : shiftX k s x'=x := by simpa [x'] using shiftX_cancel k (-s) x
  have hyy : shiftX k t y'=y := by simpa [y'] using shiftX_cancel k (-t) y
  have h1 : uniqueOpt (feasible A (b+s•bdir A k)) (dot c) (shiftX k s x') := by rwa [hxx]
  have h2 : uniqueOpt (feasible A (b+t•bdir A k)) (dot c) (shiftX k t y') := by rwa [hyy]
  rw [←hxx,slack_shift,if_pos rfl] at hp
  rw [←hyy,slack_shift,if_pos rfl] at hpy
  exact positive_fiber _ _ k (slack_affine A b) (dot_affine c) hst _ _
    (translate_opt A b c k s x' h1) (translate_opt A b c k t y' h2) hp hpy

def cdir (A : AMat I J) (k : Index I J) : V I :=
  match k with | Sum.inl i => unit i | Sum.inr j => -A j

def offset (b : V J) (k : Index I J) : ℝ :=
  match k with | Sum.inl _ => 0 | Sum.inr j => b j

theorem objective_tilt (A : AMat I J) (b : V J) (c : V I) (k : Index I J) (t : ℝ) (x : V I) :
    tilted (dot c) (slack A b k) t x = dot (c+t•cdir A k) x + t*offset b k := by
  have he : dot (c+t•cdir A k) x = dot c x + t*dot (cdir A k) x := by
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  rw [he]
  cases k with
  | inl i => simp [tilted,slack,offset,cdir,dot,unit,ite_mul]
  | inr j =>
    simp only [tilted,slack,offset,cdir,dot,Pi.neg_apply,neg_mul,sum_neg_distrib]
    ring

theorem opt_tilt (A : AMat I J) (b : V J) (c : V I) (k : Index I J) (t : ℝ) (x : V I)
    (h : optimum (feasible A b) (dot (c+t•cdir A k)) x) :
    optimum (feasible A b) (tilted (dot c) (slack A b k) t) x := by
  refine ⟨h.1,?_⟩
  intro y hy
  rw [objective_tilt,objective_tilt]
  exact add_le_add_left (h.2 _ hy) _

theorem down_actual (A : AMat I J) (b : V J) (c : V I) (k : Index I J) {s t p δ : ℝ} (hp : 0<p) (hst:s≤t)
    (x y x' : V I)
    (hx : optimum (feasible A b) (dot (c+s•cdir A k)) x)
    (hy : optimum (feasible A b) (dot (c+t•cdir A k)) y)
    (hx' : x'∈feasible A b) (hzx : p≤slack A b k x) (hzx' : slack A b k x'≤p/2)
    (hgap : dot (c+t•cdir A k) y-dot (c+t•cdir A k) x'≤δ) :
    t-s≤2*δ/p := by
  apply down_fiber _ _ _ hp hst x y x' (opt_tilt A b c k s x hx) (opt_tilt A b c k t y hy) hx' hzx hzx'
  rw [objective_tilt,objective_tilt]; linarith

theorem up_actual (A : AMat I J) (b : V J) (c : V I) (k : Index I J) {s t p δ : ℝ} (hp : 0<p) (hst:s≤t)
    (x y x' : V I)
    (hx : optimum (feasible A b) (dot (c+s•cdir A k)) x)
    (hy : optimum (feasible A b) (dot (c+t•cdir A k)) y)
    (hx' : x'∈feasible A b) (hzy : slack A b k y=0) (hzx' : p/2≤slack A b k x')
    (hgap : dot (c+s•cdir A k) x-dot (c+s•cdir A k) x'≤δ) :
    t-s≤2*δ/p := by
  apply up_fiber _ _ _ hp hst x y x' (opt_tilt A b c k s x hx) (opt_tilt A b c k t y hy) hx' hzy hzx'
  rw [objective_tilt,objective_tilt]; linarith

#print axioms primal_line
#print axioms down_actual
#print axioms up_actual
end
end LPLine
