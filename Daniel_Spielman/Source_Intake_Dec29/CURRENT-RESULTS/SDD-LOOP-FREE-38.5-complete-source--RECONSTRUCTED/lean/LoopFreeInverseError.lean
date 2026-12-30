import LoopFreeChain
open Finset Matrix
open scoped BigOperators
namespace LoopFree
noncomputable section
variable {V:Type*} [Fintype V] [DecidableEq V]
abbrev Form (V:Type*):= (V→ℝ)→ℝ
def formApprox (f g:Form V) (ε:ℝ):Prop:=
  ∀x,Real.exp (-ε)*f x≤g x∧g x≤Real.exp ε*f x
lemma formApprox_trans {f g h:Form V} {ε η:ℝ} (h1:formApprox f g ε) (h2:formApprox g h η):
    formApprox f h (ε+η):=by
  intro x
  obtain ⟨hlo1,hhi1⟩:=h1 x
  obtain ⟨hlo2,hhi2⟩:=h2 x
  constructor
  · rw [neg_add,Real.exp_add, mul_comm (Real.exp (-ε)) (Real.exp (-η)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlo1 (Real.exp_nonneg _)).trans hlo2
  · rw [Real.exp_add,mul_comm (Real.exp ε) (Real.exp η),mul_assoc]
    exact hhi2.trans (mul_le_mul_of_nonneg_left hhi1 (Real.exp_nonneg _))
def liftForm (C:Form V) (T:(V→ℝ)→(V→ℝ)) (f:Form V):Form V:=
  fun x=>(C x+f (T x))/2
lemma liftForm_approx (C:Form V) (T:(V→ℝ)→(V→ℝ)) (f g:Form V) (ε:ℝ)
    (hε:0≤ε) (hC:∀x,0≤C x) (h:formApprox f g ε):
    formApprox (liftForm C T f) (liftForm C T g) ε:=by
  intro x
  obtain ⟨h1,h2⟩:=h (T x)
  have h3:=mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith: -ε≤0)) (hC x)
  have h4:=mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hε) (hC x)
  unfold liftForm
  constructor <;> nlinarith
def diagInvForm (d:V→ℝ):Form V:=dq (fun i=>(d i)⁻¹)
def inverseInput (A:Matrix V V ℝ) (d:V→ℝ) (x:V→ℝ):V→ℝ:=
  fun i=>x i+∑j,A i j*x j/d j
def liftAt (A:ℕ→Matrix V V ℝ) (d:ℕ→V→ℝ) (i:ℕ) (f:Form V):Form V:=
  liftForm (diagInvForm (d i)) (inverseInput (A i) (d i)) f
def unroll (A:ℕ→Matrix V V ℝ) (d:ℕ→V→ℝ) : ℕ→ℕ→Form V
  | 0,i=>diagInvForm (d i)
  | m+1,i=>liftAt A d i (unroll A d m (i+1))
def errSum (ε:ℕ→ℝ) (β:ℝ):ℕ→ℕ→ℝ
  | 0,_=>β
  | m+1,i=>ε i+errSum ε β m (i+1)
lemma err_nonneg (ε:ℕ→ℝ) (β:ℝ) (he:∀i,0≤ε i) (hb:0≤β) (m i:ℕ):
    0≤errSum ε β m i:=by
  induction m generalizing i with
  | zero=>exact hb
  | succ m ih=>exact add_nonneg (he i) (ih _)
lemma errSum_bound (ε:ℕ→ℝ) (β δ:ℝ) (he:∀i,ε i≤δ) (m i:ℕ):
    errSum ε β m i≤β+(m:ℝ)*δ:=by
  induction m generalizing i with
  | zero=>simp [errSum]
  | succ m ih=>
    rw [errSum,Nat.cast_succ]
    linarith [he i,ih (i+1)]
def inverseForm (A:Matrix V V ℝ) (d:V→ℝ):Form V:=q ((diagonal d-A)⁻¹)
/-- Accumulated exact inverse-recursion error: local estimate is the published
Peng–Spielman Lemma 4.2, which does not involve successive diagonal similarity.
All lifting, error accumulation, and actual inverse form are checked here. -/
theorem actual_inverse_error (A:ℕ→Matrix V V ℝ) (d:ℕ→V→ℝ) (ε:ℕ→ℝ) (β:ℝ) (N:ℕ)
    (he:∀i,0≤ε i) (hb:0≤β) (hd:∀i j,0<d i j)
    (hlocal:∀i<N,formApprox (inverseForm (A i) (d i))
      (liftAt A d i (inverseForm (A (i+1)) (d (i+1)))) (ε i))
    (hterminal:formApprox (inverseForm (A N) (d N)) (diagInvForm (d N)) β):
    formApprox (inverseForm (A 0) (d 0)) (unroll A d N 0) (errSum ε β N 0):=by
  have hgen (m i:ℕ) (hi:i+m=N):formApprox (inverseForm (A i) (d i)) (unroll A d m i) (errSum ε β m i):=by
    induction m generalizing i with
    | zero=>
      have hh:i=N:=by omega
      subst i
      exact hterminal
    | succ m ih=>
      have hh:=ih (i+1) (by omega)
      have hl:=hlocal i (by omega)
      have hC:∀x,0≤diagInvForm (d i) x:=by
        intro x; exact sum_nonneg (fun j _=>mul_nonneg (inv_nonneg.mpr (hd i j).le) (_root_.sq_nonneg _))
      have hLift:=liftForm_approx (diagInvForm (d i)) (inverseInput (A i) (d i))
        _ _ _ (err_nonneg ε β he hb m (i+1)) hC hh
      exact formApprox_trans hl hLift
  exact hgen N 0 (by omega)
end
end LoopFree
#print axioms LoopFree.actual_inverse_error
