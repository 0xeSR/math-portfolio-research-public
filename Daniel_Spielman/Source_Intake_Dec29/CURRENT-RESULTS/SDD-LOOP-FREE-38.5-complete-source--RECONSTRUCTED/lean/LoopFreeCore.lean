import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.PosDef
open Finset Matrix
open scoped BigOperators
namespace LoopFree
noncomputable section
variable {V:Type*} [Fintype V] [DecidableEq V]
def q (A:Matrix V V ℝ) (x:V→ℝ):ℝ:=∑i,∑j,x i*A i j*x j
def dq (d x:V→ℝ):ℝ:=∑i,d i*(x i)^2
def symm (A:Matrix V V ℝ):Prop:=∀i j,A i j=A j i
def upper (A:Matrix V V ℝ) (d:V→ℝ) (α:ℝ):Prop:=∀x,q A x≤α*dq d x
def pair (A:Matrix V V ℝ) (d:V→ℝ) (α β:ℝ):Prop:=
  (∀i,0<d i)∧(∀i j,0≤A i j)∧symm A∧upper A d α∧(∀x,-β*dq d x≤q A x)
lemma q_abs_bound (A:Matrix V V ℝ) (hA:∀i j,0≤A i j) (x:V→ℝ):
    |q A x|≤q A (fun i=>|x i|):=by
  unfold q
  calc
    _ ≤ ∑i,|∑j,x i*A i j*x j|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑i,∑j,|x i*A i j*x j|:=sum_le_sum fun _ _=>Finset.abs_sum_le_sum_abs _ _
    _ = _:=by simp_rw [abs_mul,abs_of_nonneg (hA _ _)]
lemma dq_abs (d x:V→ℝ):dq d (fun i=>|x i|)=dq d x:=by simp [dq,sq_abs]
lemma upper_abs (A:Matrix V V ℝ) (d:V→ℝ) (α:ℝ) (hA:∀i j,0≤A i j) (h:upper A d α) (x:V→ℝ):
    |q A x|≤α*dq d x:=by
  exact (q_abs_bound A hA x).trans (by rw [←dq_abs d x];exact h _)
def bil (A:Matrix V V ℝ) (x y:V→ℝ):ℝ:=∑i,∑j,x i*A i j*y j
lemma bil_sym (A:Matrix V V ℝ) (hs:symm A) (x y:V→ℝ):bil A x y=bil A y x:=by
  unfold bil
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [hs j i];ring
lemma q_polar (A:Matrix V V ℝ) (hs:symm A) (x y:V→ℝ) (a:ℝ):
    q A (fun i=>a*x i+y i)-q A (fun i=>a*x i-y i)=4*a*bil A x y:=by
  have h (t:ℝ):q A (fun i=>a*x i+t*y i)=a^2*q A x+a*t*bil A x y+a*t*bil A y x+t^2*q A y:=by
    unfold q bil
    simp_rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  have hp:=h 1
  simp only [one_mul] at hp
  rw [show (fun i=>a*x i-y i)=(fun i=>a*x i+(-1:ℝ)*y i) by funext i;ring,hp,h (-1),bil_sym A hs y x]
  ring
lemma dq_polar (d x y:V→ℝ) (a:ℝ):
    dq d (fun i=>a*x i+y i)+dq d (fun i=>a*x i-y i)=2*(a^2*dq d x+dq d y):=by
  unfold dq
  simp_rw [mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring
def sqA (A:Matrix V V ℝ) (d:V→ℝ):Matrix V V ℝ:=fun i j=>∑l,A i l*A l j/d l
def stepVec (A:Matrix V V ℝ) (d x:V→ℝ) :V→ℝ:=fun i=>(∑j,A i j*x j)/d i
lemma step_sq_eq (A:Matrix V V ℝ) (hs:symm A) (d x:V→ℝ) (hd:∀i,0<d i):
    q (sqA A d) x=dq d (stepVec A d x):=by
  unfold q sqA dq stepVec
  simp_rw [mul_sum,sum_mul]
  calc
    _ = ∑i,∑l,∑j,x i*(A i l*A l j/d l)*x j:=by
      apply sum_congr rfl;intro i _;rw [sum_comm]
    _ = ∑l,∑i,∑j,x i*(A i l*A l j/d l)*x j:=sum_comm
    _ = _:=by
      apply sum_congr rfl;intro l _
      have hl:=hd l
      rw [div_pow]
      field_simp
      simp_rw [sq, sum_mul,mul_sum]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      rw [hs i l];field_simp <;> ring
lemma step_bil_eq (A:Matrix V V ℝ) (hs:symm A) (d x:V→ℝ) (hd:∀i,0<d i):
    bil A x (stepVec A d x)=dq d (stepVec A d x):=by
  unfold bil dq stepVec
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [div_pow]
  field_simp
  rw [sq,sum_mul,←sum_div]
  congr 1
  apply sum_congr rfl;intro j _
  rw [hs j i];ring
theorem square_upper (A:Matrix V V ℝ) (d:V→ℝ) (α:ℝ) (ha:0<α)
    (hd:∀i,0<d i) (hs:symm A) (hA:∀i j,0≤A i j) (hu:upper A d α):
    upper (sqA A d) d (α^2):=by
  intro x
  let y:=stepVec A d x
  have h1:=upper_abs A d α hA hu (fun i=>α*x i+y i)
  have h2:=upper_abs A d α hA hu (fun i=>α*x i-y i)
  have h3:=add_le_add (le_abs_self _ |>.trans h1) (neg_le_abs _ |>.trans h2)
  have hpolar:=q_polar A hs x y α
  have hdiag:=dq_polar d x y α
  have hb:=step_bil_eq A hs d x hd
  have hq:=step_sq_eq A hs d x hd
  change bil A x y=dq d y at hb
  change q (sqA A d) x=dq d y at hq
  rw [hq]
  apply (le_of_mul_le_mul_left _ ha)
  nlinarith
lemma sq_nonneg (A:Matrix V V ℝ) (d:V→ℝ) (hd:∀i,0<d i) (hA:∀i j,0≤A i j):
    ∀i j,0≤sqA A d i j:=by
  intro i j;unfold sqA;exact sum_nonneg (fun l _=>div_nonneg (mul_nonneg (hA i l) (hA l j)) (hd l).le)
lemma sq_symm (A:Matrix V V ℝ) (d:V→ℝ) (hs:symm A):symm (sqA A d):=by
  intro i j;unfold sqA
  apply sum_congr rfl;intro l _;rw [hs i l,hs j l];ring
end
end LoopFree
#print axioms LoopFree.square_upper
