import Std
set_option autoImplicit false
namespace R72GramAlgebra

/-- Minimal scalar laws used in the finite Choi/Gram algebra. No order,
norm, spectral theorem, probability or analytic structure is assumed. -/
class StarScalar (K : Type) where
  zero : K
  add : K→K→K
  mul : K→K→K
  star : K→K
  add_assoc : ∀ a b c, add (add a b) c=add a (add b c)
  add_comm : ∀ a b, add a b=add b a
  zero_add : ∀ a, add zero a=a
  mul_assoc : ∀ a b c, mul (mul a b) c=mul a (mul b c)
  mul_comm : ∀ a b, mul a b=mul b a
  zero_mul : ∀ a, mul zero a=zero
  mul_add : ∀ a b c, mul a (add b c)=add (mul a b) (mul a c)
  star_zero : star zero=zero
  star_add : ∀ a b, star (add a b)=add (star a) (star b)
  star_mul : ∀ a b, star (mul a b)=mul (star a) (star b)

variable {K : Type} [StarScalar K]
local notation "𝟘" => (StarScalar.zero : K)
local infixl:65 " +ᵣ " => StarScalar.add
local infixl:70 " *ᵣ " => StarScalar.mul
local notation "†" x:75 => StarScalar.star x

theorem add_zero (a : K) : a+ᵣ𝟘=a := by
  rw [StarScalar.add_comm,StarScalar.zero_add]
theorem mul_zero (a : K) : a*ᵣ𝟘=𝟘 := by
  rw [StarScalar.mul_comm,StarScalar.zero_mul]
theorem add_mul (a b c : K) : (a+ᵣb)*ᵣc=a*ᵣc+ᵣb*ᵣc := by
  rw [StarScalar.mul_comm,StarScalar.mul_add]
  rw [StarScalar.mul_comm c a,StarScalar.mul_comm c b]
theorem add_left_comm (a b c : K) : a+ᵣ(b+ᵣc)=b+ᵣ(a+ᵣc) := by
  rw [←StarScalar.add_assoc,StarScalar.add_comm a b,StarScalar.add_assoc]
theorem mul_left_comm (a b c : K) : a*ᵣ(b*ᵣc)=b*ᵣ(a*ᵣc) := by
  rw [←StarScalar.mul_assoc,StarScalar.mul_comm a b,StarScalar.mul_assoc]

def sumN (n : Nat) (f : Nat→K) : K :=
  match n with
  | 0 => 𝟘
  | n+1 => sumN n f+ᵣ f n

theorem sum_ext (n : Nat) (f g : Nat→K) (h : ∀ i, i<n → f i=g i) :
    sumN n f=sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat→K) :
    sumN n (fun i=>f i+ᵣg i)=sumN n f+ᵣsumN n g := by
  induction n with
  | zero => simp [sumN,StarScalar.zero_add]
  | succ n ih =>
    simp only [sumN,ih]
    simp [StarScalar.add_comm,add_left_comm]

theorem sum_mul_left (n : Nat) (a : K) (f : Nat→K) :
    sumN n (fun i=>a*ᵣf i)=a*ᵣsumN n f := by
  induction n with
  | zero => simp [sumN,mul_zero]
  | succ n ih => simp [sumN,ih,StarScalar.mul_add]

theorem sum_mul_right (n : Nat) (a : K) (f : Nat→K) :
    sumN n (fun i=>f i*ᵣa)=sumN n f*ᵣa := by
  induction n with
  | zero => simp [sumN,StarScalar.zero_mul]
  | succ n ih => simp [sumN,ih,add_mul]

theorem star_sum (n : Nat) (f : Nat→K) :
    †(sumN n f)=sumN n (fun i=>†(f i)) := by
  induction n with
  | zero => simp [sumN,StarScalar.star_zero]
  | succ n ih => simp [sumN,StarScalar.star_add,ih]

theorem sum_zero (n : Nat) : sumN n (fun _=>𝟘)=𝟘 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumN,ih,StarScalar.zero_add]

theorem sum_swap (n m : Nat) (f : Nat→Nat→K) :
    sumN n (fun i=>sumN m (f i))=sumN m (fun j=>sumN n (fun i=>f i j)) := by
  induction n with
  | zero => simp [sumN,sum_zero]
  | succ n ih =>
    simp only [sumN,ih]
    rw [sum_add]

theorem sum_pair (n m : Nat) (f g : Nat→K) :
    sumN n f*ᵣsumN m g =
      sumN n (fun i=>sumN m (fun j=>f i*ᵣg j)) := by
  rw [←sum_mul_right]
  apply sum_ext
  intro i _
  rw [sum_mul_left]

theorem sum_four_reorder (n m h l : Nat) (f : Nat→Nat→Nat→Nat→K) :
    sumN n (fun i=>sumN m (fun j=>sumN h (fun a=>sumN l (fun b=>f i j a b)))) =
    sumN h (fun a=>sumN l (fun b=>sumN n (fun i=>sumN m (fun j=>f i j a b)))) := by
  calc
    _ = sumN n (fun i=>sumN h (fun a=>sumN m (fun j=>sumN l (fun b=>f i j a b)))) := by
      apply sum_ext; intro i _; exact sum_swap m h _
    _ = sumN h (fun a=>sumN n (fun i=>sumN m (fun j=>sumN l (fun b=>f i j a b)))) :=
      sum_swap n h _
    _ = sumN h (fun a=>sumN n (fun i=>sumN l (fun b=>sumN m (fun j=>f i j a b)))) := by
      apply sum_ext; intro a _; apply sum_ext; intro i _; exact sum_swap m l _
    _ = _ := by
      apply sum_ext; intro a _; exact sum_swap n l _

def choi (m : Nat) (V : Nat→Nat→K) (i j : Nat) : K :=
  sumN m (fun a=>V a i*ᵣ†(V a j))
def gram (n : Nat) (V : Nat→Nat→K) (a b : Nat) : K :=
  sumN n (fun i=>†(V a i)*ᵣV b i)
def trSquare (n : Nat) (X : Nat→Nat→K) : K :=
  sumN n (fun i=>sumN n (fun j=>X i j*ᵣX j i))

/-- Exact four-index Gram/Choi purity identity Tr[(VV*)²]=Tr[(V*V)²].
This is the finite algebra behind the pair-history covariance expansion. -/
theorem choi_gram_purity (n m : Nat) (V : Nat→Nat→K) :
    trSquare n (choi m V)=trSquare m (gram n V) := by
  unfold trSquare choi gram
  calc
    _ = sumN n (fun i=>sumN n (fun j=>sumN m (fun a=>sumN m (fun b=>
          (V a i*ᵣ†(V a j))*ᵣ(V b j*ᵣ†(V b i)))))) := by
      apply sum_ext; intro i _; apply sum_ext; intro j _
      exact sum_pair m m _ _
    _ = sumN m (fun a=>sumN m (fun b=>sumN n (fun i=>sumN n (fun j=>
          (V a i*ᵣ†(V a j))*ᵣ(V b j*ᵣ†(V b i)))))) := sum_four_reorder n n m m _
    _ = sumN m (fun a=>sumN m (fun b=>sumN n (fun i=>sumN n (fun j=>
          (†(V b i)*ᵣV a i)*ᵣ(†(V a j)*ᵣV b j))))) := by
      apply sum_ext; intro a _; apply sum_ext; intro b _; apply sum_ext; intro i _
      apply sum_ext; intro j _
      simp [StarScalar.mul_assoc,StarScalar.mul_comm,mul_left_comm]
    _ = _ := by
      apply sum_ext; intro a _; apply sum_ext; intro b _
      rw [←sum_pair]
      exact StarScalar.mul_comm _ _

theorem sum_delta (m a : Nat) (f : Nat→K) (ha : a<m) :
    sumN m (fun b=>if a=b then f b else 𝟘)=f a := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : a=m
    · subst a
      simp only [sumN]
      have h0 : sumN m (fun b=>if m=b then f b else 𝟘)=𝟘 := by
        calc
          _ = sumN m (fun _=>𝟘) := by
            apply sum_ext
            intro b hb
            simp [show m≠b by omega]
          _ = _ := sum_zero m
      simp [h0,StarScalar.zero_add]
    · simp [sumN,h,ih (by omega),add_zero]

def rotate (m : Nat) (U V : Nat→Nat→K) (k i : Nat) : K :=
  sumN m (fun a=>U k a*ᵣ V a i)

def crossChoi (m : Nat) (V W : Nat→Nat→K) (i j : Nat) : K :=
  sumN m (fun a=>V a i*ᵣ†(W a j))

/-- Matched environment basis changes preserve the full cross-Choi operator,
including different actual and comparison Stinespring families. -/
theorem rotate_crossChoi (m l : Nat) (U V W : Nat→Nat→K) (s : K)
    (hU : ∀ a b, a<m → b<m →
      sumN l (fun k=>U k a*ᵣ†(U k b))=(if a=b then s else 𝟘))
    (i j : Nat) :
    crossChoi l (rotate m U V) (rotate m U W) i j=s*ᵣcrossChoi m V W i j := by
  unfold crossChoi rotate
  calc
    _ = sumN l (fun k=>sumN m (fun a=>sumN m (fun b=>
          (U k a*ᵣV a i)*ᵣ(†(U k b)*ᵣ†(W b j))))) := by
      apply sum_ext; intro k _
      rw [star_sum]
      calc
        _ = sumN m (fun a=>U k a*ᵣV a i)*ᵣ
            sumN m (fun b=>†(U k b)*ᵣ†(W b j)) := by
          congr 1
          apply sum_ext; intro b _
          exact StarScalar.star_mul _ _
        _ = _ := sum_pair m m _ _
    _ = sumN m (fun a=>sumN l (fun k=>sumN m (fun b=>
          (U k a*ᵣV a i)*ᵣ(†(U k b)*ᵣ†(W b j))))) := sum_swap l m _
    _ = sumN m (fun a=>sumN m (fun b=>sumN l (fun k=>
          (U k a*ᵣV a i)*ᵣ(†(U k b)*ᵣ†(W b j))))) := by
      apply sum_ext; intro a _; exact sum_swap l m _
    _ = sumN m (fun a=>sumN m (fun b=>
          (V a i*ᵣ†(W b j))*ᵣsumN l (fun k=>U k a*ᵣ†(U k b)))) := by
      apply sum_ext; intro a _; apply sum_ext; intro b _
      rw [←sum_mul_left]
      apply sum_ext; intro k _
      simp [StarScalar.mul_assoc,StarScalar.mul_comm,mul_left_comm]
    _ = sumN m (fun a=>sumN m (fun b=>
          if a=b then (V a i*ᵣ†(W b j))*ᵣs else 𝟘)) := by
      apply sum_ext; intro a ha; apply sum_ext; intro b hb
      rw [hU a b ha hb]
      by_cases h : a=b <;> simp [h,mul_zero]
    _ = sumN m (fun a=>(V a i*ᵣ†(W a j))*ᵣs) := by
      apply sum_ext; intro a ha
      exact sum_delta m a _ ha
    _ = _ := by rw [sum_mul_right,StarScalar.mul_comm]

/-- A finite environment basis change with scaled conjugate column
orthogonality preserves the Choi operator up to the same scale.
No hypothesis on V or on the selection of U depending on V is needed. -/
theorem rotate_choi (m l : Nat) (U V : Nat→Nat→K) (s : K)
    (hU : ∀ a b, a<m → b<m →
      sumN l (fun k=>U k a*ᵣ†(U k b))=(if a=b then s else 𝟘))
    (i j : Nat) :
    choi l (rotate m U V) i j=s*ᵣchoi m V i j :=
  rotate_crossChoi m l U V V s hU i j

def trace (n : Nat) (X : Nat→Nat→K) : K :=
  sumN n (fun i=>X i i)
def matVec (n : Nat) (P : Nat→Nat→K) (v : Nat→K) (i : Nat) : K :=
  sumN n (fun j=>P i j*ᵣv j)
def traceProduct (n : Nat) (P J : Nat→Nat→K) : K :=
  sumN n (fun i=>sumN n (fun j=>P i j*ᵣJ j i))

theorem trace_choi_gram (n m : Nat) (V : Nat→Nat→K) :
    trace n (choi m V)=trace m (gram n V) := by
  unfold trace choi gram
  rw [sum_swap]
  apply sum_ext; intro a _; apply sum_ext; intro i _
  exact StarScalar.mul_comm _ _

/-- Trace test against a finite Choi sum, expressed exactly as the sum of
its Kraus-vector quadratic evaluations. -/
theorem projected_trace (n m : Nat) (P V : Nat→Nat→K) :
    traceProduct n P (choi m V)=
    sumN m (fun a=>sumN n (fun i=>†(V a i)*ᵣmatVec n P (V a) i)) := by
  unfold traceProduct choi matVec
  calc
    _ = sumN n (fun i=>sumN n (fun j=>sumN m (fun a=>
        P i j*ᵣ(V a j*ᵣ†(V a i))))) := by
      apply sum_ext; intro i _; apply sum_ext; intro j _
      rw [sum_mul_left]
    _ = sumN n (fun i=>sumN m (fun a=>sumN n (fun j=>
        P i j*ᵣ(V a j*ᵣ†(V a i))))) := by
      apply sum_ext; intro i _; exact sum_swap n m _
    _ = sumN m (fun a=>sumN n (fun i=>sumN n (fun j=>
        P i j*ᵣ(V a j*ᵣ†(V a i))))) := sum_swap n m _
    _ = _ := by
      apply sum_ext; intro a _; apply sum_ext; intro i _
      rw [←sum_mul_left]
      apply sum_ext; intro j _
      simp [StarScalar.mul_assoc,StarScalar.mul_comm]

/-- If a trace-test projector fixes every selected heavy Kraus vector,
it captures exactly their full Choi trace. Projection existence and rank
bounds are separate analytic/linear-algebra interfaces. -/
theorem heavy_capture (n m : Nat) (P V : Nat→Nat→K)
    (h : ∀ a i, a<m → i<n → matVec n P (V a) i=V a i) :
    traceProduct n P (choi m V)=trace n (choi m V) := by
  rw [projected_trace,trace_choi_gram]
  unfold trace gram
  apply sum_ext; intro a ha; apply sum_ext; intro i hi
  rw [h a i ha hi]

/-- Concrete exact complex rationals (not floating point). -/
structure QComplex where
  re : Rat
  im : Rat

namespace QComplex
def z : QComplex := ⟨0,0⟩
def add (a b : QComplex) : QComplex := ⟨a.re+b.re,a.im+b.im⟩
def mul (a b : QComplex) : QComplex :=
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def star (a : QComplex) : QComplex := ⟨a.re,-a.im⟩

theorem rat_mul_left_comm (a b c : Rat) : a*(b*c)=b*(a*c) := by
  rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]

theorem add_assoc (a b c : QComplex) : add (add a b) c=add a (add b c) := by
  simp [add,Rat.add_assoc]
theorem add_comm (a b : QComplex) : add a b=add b a := by
  simp [add,Rat.add_comm]
theorem zero_add (a : QComplex) : add z a=a := by
  cases a; simp [add,z,Rat.zero_add]
theorem mul_assoc (a b c : QComplex) : mul (mul a b) c=mul a (mul b c) := by
  simp [mul,Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,
    Rat.neg_add,Rat.mul_comm,rat_mul_left_comm,
    Rat.add_assoc,Rat.add_comm,Rat.add_left_comm]
theorem mul_comm (a b : QComplex) : mul a b=mul b a := by
  simp [mul,Rat.mul_comm,Rat.add_comm]
theorem zero_mul (a : QComplex) : mul z a=z := by
  simp [mul,z,Rat.zero_mul,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.zero_add]
theorem mul_add (a b c : QComplex) : mul a (add b c)=add (mul a b) (mul a c) := by
  simp [mul,add,Rat.sub_eq_add_neg,Rat.mul_add,Rat.neg_add,
    Rat.add_assoc,Rat.add_left_comm]
theorem star_zero : star z=z := by simp [star,z,Rat.neg_zero]
theorem star_add (a b : QComplex) : star (add a b)=add (star a) (star b) := by
  simp [star,add,Rat.neg_add]
theorem star_mul (a b : QComplex) : star (mul a b)=mul (star a) (star b) := by
  simp [star,mul,Rat.sub_eq_add_neg,Rat.neg_add,Rat.neg_mul,Rat.mul_neg,Rat.neg_neg]

instance : StarScalar QComplex where
  zero := z
  add := add
  mul := mul
  star := star
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  zero_mul := zero_mul
  mul_add := mul_add
  star_zero := star_zero
  star_add := star_add
  star_mul := star_mul

/-- Concrete complex-rational instance of the finite purity identity. -/
theorem rational_choi_gram (n m : Nat) (V : Nat→Nat→QComplex) :
    trSquare n (choi m V)=trSquare m (gram n V) :=
  choi_gram_purity n m V

theorem rational_rotation (m l : Nat) (U V : Nat→Nat→QComplex) (s : QComplex)
    (hU : ∀ a b, a<m → b<m →
      sumN l (fun k=>U k a*ᵣ†(U k b))=(if a=b then s else z)) (i j : Nat) :
    choi l (rotate m U V) i j=s*ᵣchoi m V i j :=
  rotate_choi m l U V s hU i j

end QComplex
end R72GramAlgebra
