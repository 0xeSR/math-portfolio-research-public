import Std
set_option autoImplicit false
namespace R72PauliBell

/-- Binary computational basis words of exactly n qubits. -/
inductive Bits : Nat → Type where
| nil : Bits 0
| cons {n : Nat} : Bool → Bits n → Bits (n+1)
deriving DecidableEq

def xor {n : Nat} : Bits n→Bits n→Bits n
| .nil,.nil => .nil
| .cons a x,.cons b y => .cons (a != b) (xor x y)

theorem xor_right_cancel {n : Nat} (x y : Bits n) :
    xor (xor x y) y=x := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    cases x with
    | cons a x =>
      cases y with
      | cons b y =>
        cases a <;> cases b <;> simp [xor,ih]

theorem xor_inj_right {n : Nat} (x y z : Bits n) :
    xor x z=xor y z ↔ x=y := by
  constructor
  · intro h
    have H := congrArg (fun w=>xor w z) h
    simpa [xor_right_cancel] using H
  · intro h; rw[h]

theorem xor_solve {n : Nat} (x y z : Bits n) :
    xor x y=z ↔ x=xor z y := by
  constructor
  · intro h
    have H := congrArg (fun w=>xor w y) h
    simpa [xor_right_cancel] using H
  · intro h
    rw[h,xor_right_cancel]

/-- Integer-valued character (-1)^(z·y). Real signed Pauli representatives
are sufficient because their global phases do not change conjugation. -/
def char {n : Nat} : Bits n→Bits n→Int
| .nil,.nil => 1
| .cons z zs,.cons y ys => (if z && y then -1 else 1)*char zs ys

theorem char_symm {n : Nat} (x y : Bits n) : char x y=char y x := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    cases x with
    | cons a x =>
      cases y with
      | cons b y => cases a <;> cases b <;> simp [char,ih]

def sumBits : (n : Nat) → (Bits n→Int) → Int
| 0,f => f .nil
| n+1,f => sumBits n (fun w=>f (.cons false w))+sumBits n (fun w=>f (.cons true w))

theorem sum_ext {n : Nat} (f g : Bits n→Int) (h : ∀ x,f x=g x) :
    sumBits n f=sumBits n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumBits]
    rw [ih _ _ (fun w=>h (.cons false w)),ih _ _ (fun w=>h (.cons true w))]

theorem sum_zero (n : Nat) : sumBits n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumBits,ih]

theorem sum_mul {n : Nat} (c : Int) (f : Bits n→Int) :
    sumBits n (fun x=>c*f x)=c*sumBits n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumBits,ih,Int.mul_add]

theorem sum_const (n : Nat) (c : Int) :
    sumBits n (fun _=>c)=(2:Int)^n*c := by
  induction n with
  | zero => simp [sumBits]
  | succ n ih => simp [sumBits,ih,Int.pow_succ,Int.two_mul,Int.mul_comm,Int.mul_add]

theorem sum_delta {n : Nat} (y : Bits n) (f : Bits n→Int) :
    sumBits n (fun x=>if x=y then f x else 0)=f y := by
  induction n with
  | zero => cases y; simp [sumBits]
  | succ n ih =>
    cases y with
    | cons b y =>
      cases b with
      | false =>
        simp [sumBits,ih,sum_zero]
      | true =>
        simp [sumBits,ih,sum_zero]

/-- Exact Walsh character orthogonality over every n-qubit word. -/
theorem char_orth {n : Nat} (z w : Bits n) :
    sumBits n (fun y=>char z y*char w y)=if z=w then (2:Int)^n else 0 := by
  induction n with
  | zero => cases z; cases w; simp [sumBits,char]
  | succ n ih =>
    cases z with
    | cons a z =>
      cases w with
      | cons b w =>
        have H : sumBits n (fun y=>-(char z y*char w y))=
            -sumBits n (fun y=>char z y*char w y) := by
            simpa [Int.neg_mul] using sum_mul (-1) (fun y=>char z y*char w y)
        cases a <;> cases b
        all_goals simp only [sumBits,char,Bool.false_and,Bool.true_and,
          Bool.false_eq_true,↓reduceIte,Int.one_mul,Int.neg_mul,Int.neg_neg,
          Int.mul_neg,Bits.cons.injEq]
        · rw [ih z w]
          by_cases hz : z=w <;> simp [hz,Int.pow_succ,Int.mul_comm,Int.two_mul]
        · rw [H]; simp; omega
        · rw [H]; simp; omega
        · rw [ih z w]
          by_cases hz : z=w <;> simp [hz,Int.pow_succ,Int.mul_comm,Int.two_mul]

/-- Unnormalized real Bell vector for Pauli label (x,z), in computational
pair coordinates (a,b). Physical normalized projector uses denominator 2^n. -/
def bell {n : Nat} (x z a b : Bits n) : Int :=
    if a=xor x b then char z b else 0

/-- The n-qubit Pauli-labelled Bell vectors are exactly orthogonal with
squared norm 2^n. This is a concrete integer amplitude identity. -/
theorem bell_orth {n : Nat} (x z u v : Bits n) :
    sumBits n (fun b=>sumBits n (fun a=>bell x z a b*bell u v a b)) =
      if x=u ∧ z=v then (2:Int)^n else 0 := by
  have H : sumBits n (fun b=>sumBits n (fun a=>bell x z a b*bell u v a b)) =
      sumBits n (fun b=>if x=u then char z b*char v b else 0) := by
    apply sum_ext
    intro b
    have H1 : sumBits n (fun a=>bell x z a b*bell u v a b) =
        sumBits n (fun a=>if a=xor x b then char z b*bell u v a b else 0) := by
      apply sum_ext; intro a
      by_cases h : a=xor x b <;> simp [bell,h]
    rw[H1,sum_delta]
    unfold bell
    by_cases h : x=u
    · simp [h]
    · have hneq : xor x b≠xor u b := fun H=>h ((xor_inj_right x u b).mp H)
      simp [h,hneq]
  rw[H]
  by_cases h : x=u
  · simp [h,char_orth]
  · simp [h,sum_zero]

/-- Character sum with the roles of label and computational word exchanged. -/
theorem char_orth_dual {n : Nat} (x y : Bits n) :
    sumBits n (fun z=>char z x*char z y)=if x=y then (2:Int)^n else 0 := by
  have H : sumBits n (fun z=>char z x*char z y)=sumBits n (fun z=>char x z*char y z) := by
    apply sum_ext; intro z; rw [char_symm z x,char_symm z y]
  rw [H,char_orth]

/-- Exact Bell-projector completeness: summing all outer products divided
by 2^n gives the identity matrix on the full 2n-qubit system. -/
theorem bell_complete {n : Nat} (a b c d : Bits n) :
    sumBits n (fun x=>sumBits n (fun z=>bell x z a b*bell x z c d)) =
      if a=c ∧ b=d then (2:Int)^n else 0 := by
  have H : sumBits n (fun x=>sumBits n (fun z=>bell x z a b*bell x z c d)) =
      sumBits n (fun x=>if a=xor x b ∧ c=xor x d then
        (if b=d then (2:Int)^n else 0) else 0) := by
    apply sum_ext
    intro x
    by_cases ha : a=xor x b
    · by_cases hc : c=xor x d
      · simp [bell,ha,hc,char_orth_dual]
      · simp [bell,ha,hc,sum_zero]
    · simp [bell,ha,sum_zero]
  rw[H]
  by_cases hb : b=d
  · subst d
    have H1 : sumBits n (fun x=>if a=xor x b ∧ c=xor x b then
        (if b=b then (2:Int)^n else 0) else 0) =
      sumBits n (fun x=>if a=c ∧ x=xor a b then (2:Int)^n else 0) := by
      apply sum_ext
      intro x
      have h1 : a=xor x b ↔ x=xor a b := by
        rw [eq_comm]; exact xor_solve _ _ _
      have h2 : (a=xor x b ∧ c=xor x b) ↔ (a=c ∧ x=xor a b) := by
        constructor
        · rintro ⟨ha,hc⟩
          exact ⟨ha.trans hc.symm,h1.mp ha⟩
        · rintro ⟨he,hx⟩
          have ha := h1.mpr hx
          exact ⟨ha,he.symm.trans ha⟩
      simp [h2]
    rw[H1]
    by_cases ha : a=c
    · simp [ha,sum_delta]
    · simp [ha,sum_zero]
  · simp [hb,sum_zero]

theorem xor_comm {n : Nat} (x y : Bits n) :
    xor x y=xor y x := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    cases x with
    | cons a x =>
      cases y with
      | cons b y => cases a <;> cases b <;> simp [xor,ih]

def phi {n : Nat} (a b : Bits n) : Int := if a=b then 1 else 0

/-- Pauli X^x Z^z action on the first register of an arbitrary real
amplitude array. Global phase convention is irrelevant to the output projector. -/
def pauliAct {n : Nat} (x z : Bits n) (A : Bits n→Bits n→Int) (a b : Bits n) : Int :=
  char z (xor a x)*A (xor a x) b

theorem pauli_phi {n : Nat} (x z a b : Bits n) :
    pauliAct x z phi a b=bell x z a b := by
  have h : xor a x=b ↔ a=xor x b := by
    have H := xor_solve a x b
    rw [xor_comm b x] at H
    exact H
  by_cases H : xor a x=b
  · have H' := h.mp H
    unfold pauliAct phi bell
    rw [H]
    simp [H']
  · have H' : ¬a=xor x b := fun hh=>H (h.mpr hh)
    simp [pauliAct,phi,bell,H,H']

def overlap {n : Nat} (x z u v : Bits n) : Int :=
  sumBits n (fun b=>sumBits n (fun a=>bell x z a b*bell u v a b))

/-- Probability numerator for accepting a chosen subset of the complete
rank-one Bell measurement. The denominator is (2^n)^2: each Bell vector
has norm squared 2^n and its effect divides its outer product by 2^n. -/
def acceptNumerator {n : Nat} (s : Bits n→Bits n→Bool) (x z : Bits n) : Int :=
  sumBits n (fun u=>sumBits n (fun v=>
    if s u v then overlap x z u v*overlap x z u v else 0))

/-- Exact success response of a physical Bell measurement: arbitrary
chosen subset of labels, accepted iff the channel used that label. -/
theorem bell_accept_exact {n : Nat} (s : Bits n→Bits n→Bool) (x z : Bits n) :
    acceptNumerator s x z=if s x z then (2:Int)^n*(2:Int)^n else 0 := by
  unfold acceptNumerator overlap
  have H : sumBits n (fun u=>sumBits n (fun v=>
        if s u v then
          (sumBits n (fun b=>sumBits n (fun a=>bell x z a b*bell u v a b)))*
          (sumBits n (fun b=>sumBits n (fun a=>bell x z a b*bell u v a b))) else 0)) =
      sumBits n (fun u=>if u=x then sumBits n (fun v=>if v=z then
          (if s u v then (2:Int)^n*(2:Int)^n else 0) else 0) else 0) := by
    apply sum_ext
    intro u
    by_cases hu : u=x
    · subst u
      rw [if_pos (Eq.refl x)]
      apply sum_ext; intro v
      rw [bell_orth]
      by_cases hv : v=z
      · subst v; simp
      · have hv' : z≠v := fun h=>hv h.symm
        simp [hv,hv']
    · have hu' : x≠u := fun h=>hu h.symm
      have H0 : sumBits n (fun v=>
          if s u v then
            (sumBits n (fun b=>sumBits n (fun a=>bell x z a b*bell u v a b)))*
            (sumBits n (fun b=>sumBits n (fun a=>bell x z a b*bell u v a b))) else 0)=0 := by
        calc
          _ = sumBits n (fun _=>0) := by
            apply sum_ext; intro v
            rw [bell_orth]
            simp [hu']
          _ = _ := sum_zero n
      simp [hu,H0]
  rw[H,sum_delta,sum_delta]

theorem sum_add {n : Nat} (f g : Bits n→Int) :
    sumBits n (fun x=>f x+g x)=sumBits n f+sumBits n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits,ih]
    omega

theorem sum_neg {n : Nat} (f : Bits n→Int) :
    sumBits n (fun x=>-f x)=-sumBits n f := by
  have h := sum_mul (-1) f
  simpa [Int.neg_mul] using h

theorem sum_mono {n : Nat} (f g : Bits n→Int) (h : ∀ x,f x≤g x) :
    sumBits n f≤sumBits n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    simp only [sumBits]
    exact Int.add_le_add
      (ih _ _ (fun x=>h (.cons false x))) (ih _ _ (fun x=>h (.cons true x)))

def sumPairs {n : Nat} (f : Bits n→Bits n→Int) : Int :=
  sumBits n (fun x=>sumBits n (f x))

theorem pair_ext {n : Nat} (f g : Bits n→Bits n→Int)
    (h : ∀ x z,f x z=g x z) : sumPairs f=sumPairs g := by
  unfold sumPairs
  apply sum_ext; intro x
  apply sum_ext; intro z
  exact h x z

theorem pair_add {n : Nat} (f g : Bits n→Bits n→Int) :
    sumPairs (fun x z=>f x z+g x z)=sumPairs f+sumPairs g := by
  unfold sumPairs
  have H : sumBits n (fun x=>sumBits n (fun z=>f x z+g x z)) =
      sumBits n (fun x=>sumBits n (f x)+sumBits n (g x)) := by
    apply sum_ext; intro x; exact sum_add _ _
  rw[H,sum_add]

theorem pair_neg {n : Nat} (f : Bits n→Bits n→Int) :
    sumPairs (fun x z=>-f x z)=-sumPairs f := by
  unfold sumPairs
  have H : sumBits n (fun x=>sumBits n (fun z=>-f x z)) =
      sumBits n (fun x=>-sumBits n (f x)) := by
    apply sum_ext; intro x; exact sum_neg _
  rw[H,sum_neg]

theorem pair_scale {n : Nat} (c : Int) (f : Bits n→Bits n→Int) :
    sumPairs (fun x z=>c*f x z)=c*sumPairs f := by
  unfold sumPairs
  have H : sumBits n (fun x=>sumBits n (fun z=>c*f x z)) =
      sumBits n (fun x=>c*sumBits n (f x)) := by
    apply sum_ext; intro x; exact sum_mul _ _
  rw[H,sum_mul]

theorem pair_mono {n : Nat} (f g : Bits n→Bits n→Int)
    (h : ∀ x z,f x z≤g x z) : sumPairs f≤sumPairs g := by
  unfold sumPairs
  apply sum_mono; intro x
  apply sum_mono; intro z
  exact h x z

def positive (d : Int) : Int := if 0≤d then d else 0
def tv {n : Nat} (delta : Bits n→Bits n→Int) : Int :=
  sumPairs (fun x z=>positive (delta x z))

theorem positive_balance (d : Int) : positive d + -positive (-d)=d := by
  by_cases h : 0≤d
  · by_cases h' : d≤0
    · have hd : d=0 := by omega
      simp [hd,positive]
    · simp [positive,h,h']
  · have h' : d≤0 := by omega
    simp [positive,h,h']

theorem tv_balance {n : Nat} (delta : Bits n→Bits n→Int)
    (h : sumPairs delta=0) :
    tv delta=tv (fun x z=>-delta x z) := by
  have H := pair_ext
    (fun x z=>positive (delta x z)+ -positive (-delta x z))
    delta (fun x z=>positive_balance (delta x z))
  rw [pair_add,pair_neg,h] at H
  change sumPairs (fun x z=>positive (delta x z)) =
    sumPairs (fun x z=>positive (-delta x z))
  omega

theorem point_upper (d r m : Int) (hr : 0≤r) (hm : r≤m) :
    d*r≤m*positive d := by
  by_cases hd : 0≤d
  · have H := Int.mul_le_mul_of_nonneg_left hm hd
    simpa [positive,hd,Int.mul_comm] using H
  · have H := Int.mul_nonpos_of_nonpos_of_nonneg (show d≤0 by omega) hr
    simpa [positive,hd] using H

/-- Every response with per-label acceptance in [0,m] has signed bias
at most m times the classical TV numerator. The upper is independent
of probe, reference system and measurement, because only Born-probability
bounds are used. -/
theorem arbitrary_response_upper {n : Nat} (delta r : Bits n→Bits n→Int)
    (m : Int) (hr : ∀ x z,0≤r x z ∧ r x z≤m) :
    sumPairs (fun x z=>delta x z*r x z)≤m*tv delta := by
  have H := pair_mono
    (fun x z=>delta x z*r x z)
    (fun x z=>m*positive (delta x z))
    (fun x z=>point_upper _ _ _ (hr x z).1 (hr x z).2)
  rw [pair_scale] at H
  exact H

theorem arbitrary_response_two_sided {n : Nat} (delta r : Bits n→Bits n→Int)
    (m : Int) (hr : ∀ x z,0≤r x z ∧ r x z≤m)
    (hs : sumPairs delta=0) :
    sumPairs (fun x z=>delta x z*r x z)≤m*tv delta ∧
    -(sumPairs (fun x z=>delta x z*r x z))≤m*tv delta := by
  refine ⟨arbitrary_response_upper delta r m hr,?_⟩
  have H := arbitrary_response_upper (fun x z=>-delta x z) r m hr
  rw [←tv_balance delta hs] at H
  have H1 : sumPairs (fun x z=>-delta x z*r x z)=
      -(sumPairs (fun x z=>delta x z*r x z)) := by
    rw [←pair_neg]
    apply pair_ext; intro x z
    exact Int.neg_mul _ _
  rwa[H1] at H

def optimalSubset {n : Nat} (delta : Bits n→Bits n→Int) (x z : Bits n) : Bool :=
  decide (0≤delta x z)

theorem bell_attains_tv {n : Nat} (delta : Bits n→Bits n→Int) :
    sumPairs (fun x z=>delta x z*acceptNumerator (optimalSubset delta) x z) =
      ((2:Int)^n*(2:Int)^n)*tv delta := by
  calc
    _ = sumPairs (fun x z=>((2:Int)^n*(2:Int)^n)*positive (delta x z)) := by
      apply pair_ext; intro x z
      rw[bell_accept_exact]
      by_cases H : 0≤delta x z <;> simp [optimalSubset,positive,H,Int.mul_comm]
    _ = _ := pair_scale _ _

/-- Complete finite Pauli-mixture discrimination theorem in normalized
integer response form. The input is a difference of equal-total-mass
probability numerators. Arbitrary experiments have bounded responses
[0,D²], and the explicit normalized Bell-projector measurement attains
both optimal TV bias and the global upper. Arbitrary rational responses
can be represented with any common denominator via the upper theorem.
Identification of this operational bias with a separately defined
complex analytic diamond norm is not assumed or formalized here. -/
theorem finite_pauli_discrimination {n : Nat} (delta : Bits n→Bits n→Int)
    (hs : sumPairs delta=0) :
    (∀ r : Bits n→Bits n→Int,
      (∀ x z,0≤r x z ∧ r x z≤(2:Int)^n*(2:Int)^n) →
      (sumPairs (fun x z=>delta x z*r x z)≤((2:Int)^n*(2:Int)^n)*tv delta ∧
       -(sumPairs (fun x z=>delta x z*r x z))≤((2:Int)^n*(2:Int)^n)*tv delta)) ∧
    (∀ x z,0≤acceptNumerator (optimalSubset delta) x z ∧
      acceptNumerator (optimalSubset delta) x z≤(2:Int)^n*(2:Int)^n) ∧
    sumPairs (fun x z=>delta x z*acceptNumerator (optimalSubset delta) x z) =
      ((2:Int)^n*(2:Int)^n)*tv delta := by
  refine ⟨fun r hr=>arbitrary_response_two_sided delta r _ hr hs,?_,bell_attains_tv delta⟩
  intro x z
  rw[bell_accept_exact]
  have h : 0≤(2:Int)^n*(2:Int)^n := by
    exact Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg (by omega))
  cases optimalSubset delta x z <;> simp [h]

end R72PauliBell
