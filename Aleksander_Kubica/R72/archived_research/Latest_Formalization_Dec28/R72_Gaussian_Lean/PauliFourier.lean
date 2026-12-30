import PauliBell
set_option autoImplicit false
namespace R72PauliFourier
open R72PauliBell

def zeroWord : (n : Nat) → Bits n
| 0 => .nil
| n+1 => .cons false (zeroWord n)

theorem xor_zero {n : Nat} (x : Bits n) : R72PauliBell.xor x (zeroWord n)=x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    cases x with
    | cons b x => cases b <;> simp [R72PauliBell.xor,zeroWord,ih]

theorem xor_self {n : Nat} (x : Bits n) : R72PauliBell.xor x x=zeroWord n := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    cases x with
    | cons a x => cases a <;> simp [R72PauliBell.xor,zeroWord,ih]

theorem xor_assoc {n : Nat} (x y z : Bits n) :
    R72PauliBell.xor (R72PauliBell.xor x y) z=R72PauliBell.xor x (R72PauliBell.xor y z) := by
  induction n with
  | zero => cases x; cases y; cases z; rfl
  | succ n ih =>
    cases x with
    | cons a x =>
      cases y with
      | cons b y =>
        cases z with
        | cons c z => cases a <;> cases b <;> cases c <;> simp [R72PauliBell.xor,ih]

theorem char_zero {n : Nat} (x : Bits n) : char (zeroWord n) x=1 := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    cases x with
    | cons a x => simp [char,zeroWord,ih]

theorem char_xor {n : Nat} (z x y : Bits n) :
    char z (R72PauliBell.xor x y)=char z x*char z y := by
  induction n with
  | zero => cases z; cases x; cases y; rfl
  | succ n ih =>
    cases z with
    | cons a z =>
      cases x with
      | cons b x =>
        cases y with
        | cons c y =>
          cases a <;> cases b <;> cases c <;> simp [char,R72PauliBell.xor,ih,
            Int.neg_mul,Int.mul_neg,Int.neg_neg]

/-- XOR translation is an exact permutation of the finite computational
basis sum, proved directly without any group or probability library. -/
theorem sum_xor {n : Nat} (x : Bits n) (f : Bits n→Int) :
    sumBits n (fun y=>f (R72PauliBell.xor y x))=sumBits n f := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    cases x with
    | cons b x =>
      cases b
      · simp [sumBits,R72PauliBell.xor]
        rw [ih x (fun w=>f (.cons false w)),ih x (fun w=>f (.cons true w))]
      · simp [sumBits,R72PauliBell.xor]
        rw [ih x (fun w=>f (.cons true w)),ih x (fun w=>f (.cons false w))]
        exact Int.add_comm _ _

theorem sum_swap {n m : Nat} (f : Bits n→Bits m→Int) :
    sumBits n (fun x=>sumBits m (f x))=sumBits m (fun y=>sumBits n (fun x=>f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits,ih]
    rw [sum_add]

theorem sum_pair {n m : Nat} (f : Bits n→Int) (g : Bits m→Int) :
    sumBits n f*sumBits m g=
      sumBits n (fun x=>sumBits m (fun y=>f x*g y)) := by
  calc
    _ = sumBits n (fun x=>f x*sumBits m g) := by
      rw [Int.mul_comm,←sum_mul]
      apply sum_ext; intro x; exact Int.mul_comm _ _
    _ = _ := by
      apply sum_ext; intro x
      rw [sum_mul]

def fourier {n : Nat} (f : Bits n→Int) (k : Bits n) : Int :=
  sumBits n (fun x=>f x*char k x)

def convolve {n : Nat} (f g : Bits n→Int) (x : Bits n) : Int :=
  sumBits n (fun y=>f y*g (R72PauliBell.xor x y))

/-- Exact convolution theorem for arbitrary signed weights on a binary
label group. Applies to Pauli channels after Clifford propagation of labels. -/
theorem convolution_fourier {n : Nat} (f g : Bits n→Int) (k : Bits n) :
    fourier (convolve f g) k=fourier f k*fourier g k := by
  unfold fourier convolve
  calc
    _ = sumBits n (fun x=>sumBits n (fun y=>(f y*g (R72PauliBell.xor x y))*char k x)) := by
      apply sum_ext; intro x
      rw [Int.mul_comm,←sum_mul]
      apply sum_ext; intro y
      exact Int.mul_comm _ _
    _ = sumBits n (fun y=>sumBits n (fun x=>(f y*g (R72PauliBell.xor x y))*char k x)) :=
      sum_swap _
    _ = sumBits n (fun y=>sumBits n (fun x=>(f y*g x)*char k (R72PauliBell.xor x y))) := by
      apply sum_ext; intro y
      have H := sum_xor y (fun x=>(f y*g (R72PauliBell.xor x y))*char k x)
      rw [←H]
      apply sum_ext; intro x
      rw [xor_right_cancel]
    _ = sumBits n (fun y=>sumBits n (fun x=>(f y*char k y)*(g x*char k x))) := by
      apply sum_ext; intro y; apply sum_ext; intro x
      rw [char_xor]
      ac_rfl
    _ = _ := (sum_pair _ _).symm

theorem zero_fourier {n : Nat} (f : Bits n→Int) :
    fourier f (zeroWord n)=sumBits n f := by
  unfold fourier
  apply sum_ext; intro x
  simp [char_zero]

/-- Exact Walsh-Plancherel and polarized inner-product identity.
This is an all-dimension, signed-integer proof without numerical testing. -/
theorem parseval_pair {n : Nat} (f g : Bits n→Int) :
    sumBits n (fun k=>fourier f k*fourier g k)=
      (2:Int)^n*sumBits n (fun x=>f x*g x) := by
  unfold fourier
  calc
    _ = sumBits n (fun k=>sumBits n (fun x=>sumBits n (fun y=>
      (f x*char k x)*(g y*char k y)))) := by
      apply sum_ext; intro k
      exact sum_pair _ _
    _ = sumBits n (fun x=>sumBits n (fun k=>sumBits n (fun y=>
      (f x*char k x)*(g y*char k y)))) := sum_swap _
    _ = sumBits n (fun x=>sumBits n (fun y=>sumBits n (fun k=>
      (f x*char k x)*(g y*char k y)))) := by
      apply sum_ext; intro x; exact sum_swap _
    _ = sumBits n (fun x=>sumBits n (fun y=>
      (f x*g y)*sumBits n (fun k=>char k x*char k y))) := by
      apply sum_ext; intro x; apply sum_ext; intro y
      rw [←sum_mul]
      apply sum_ext; intro k
      ac_rfl
    _ = sumBits n (fun x=>sumBits n (fun y=>
      if y=x then (f x*g y)*(2:Int)^n else 0)) := by
      apply sum_ext; intro x; apply sum_ext; intro y
      rw [char_orth_dual]
      by_cases h : y=x
      · simp [h]
      · have h' : x≠y := fun hxy=>h hxy.symm
        simp [h,h']
    _ = sumBits n (fun x=>(f x*g x)*(2:Int)^n) := by
      apply sum_ext; intro x
      exact sum_delta x _
    _ = _ := by
      rw [←sum_mul]
      apply sum_ext; intro x
      exact Int.mul_comm _ _

theorem parseval_square {n : Nat} (f : Bits n→Int) :
    sumBits n (fun k=>fourier f k*fourier f k)=
      (2:Int)^n*sumBits n (fun x=>f x*f x) := parseval_pair f f

/-- Arbitrary ordered Pauli error convolution. -/
def convolutionList {n : Nat} : List (Bits n→Int)→(Bits n→Int)
| [] => fun x=>if x=zeroWord n then 1 else 0
| f::fs => convolve f (convolutionList fs)

def productAt {n : Nat} (k : Bits n) : List (Bits n→Int)→Int
| [] => 1
| f::fs => fourier f k*productAt k fs

theorem char_at_zero {n : Nat} (k : Bits n) : char k (zeroWord n)=1 := by
  rw [char_symm,char_zero]

/-- Every Fourier coefficient of arbitrary independently propagated
Pauli errors is exactly the product of the per-layer coefficients. -/
theorem convolution_list_fourier {n : Nat} (fs : List (Bits n→Int)) (k : Bits n) :
    fourier (convolutionList fs) k=productAt k fs := by
  induction fs with
  | nil =>
    change sumBits n (fun x=>(if x=zeroWord n then 1 else 0)*char k x)=1
    have H : sumBits n (fun x=>(if x=zeroWord n then 1 else 0)*char k x)=
        sumBits n (fun x=>if x=zeroWord n then char k x else 0) := by
      apply sum_ext; intro x
      by_cases h : x=zeroWord n <;> simp [h]
    rw [H,sum_delta,char_at_zero]
  | cons f fs ih =>
    simp [convolutionList,productAt,convolution_fourier,ih]

end R72PauliFourier
