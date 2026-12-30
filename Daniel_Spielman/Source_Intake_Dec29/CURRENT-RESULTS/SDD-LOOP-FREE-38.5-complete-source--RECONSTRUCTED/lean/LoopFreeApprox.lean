import LoopFreeStep
open Finset Matrix
open scoped BigOperators
namespace LoopFree
noncomputable section
variable {V:Type*} [Fintype V] [DecidableEq V]
def approx (A B:Matrix V V ℝ) (d e:V→ℝ) (ε:ℝ):Prop:=
  ∀x,Real.exp (-ε)*(dq d x-q A x)≤dq e x-q B x∧
    dq e x-q B x≤Real.exp ε*(dq d x-q A x)
lemma dq_mono (d e:V→ℝ) (h:∀i,d i≤e i) (x:V→ℝ):dq d x≤dq e x:=
  sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (h i) (_root_.sq_nonneg _))
lemma dq_scale (d x:V→ℝ) (a:ℝ):dq (fun i=>a*d i) x=a*dq d x:=by
  unfold dq;rw [mul_sum];apply sum_congr rfl;intro i _;ring
def nextAlpha (a ε:ℝ):ℝ:=1-(1-a^2)*Real.exp (-2*ε)
theorem approx_without_loops (A B:Matrix V V ℝ) (d e:V→ℝ) (a ε:ℝ)
    (ha:0≤a) (ha1:a<1) (hε:0≤ε)
    (hpair:pair A d a a) (hAZ:∀i,A i i=0) (hBZ:∀i,B i i=0)
    (hB:∀i j,0≤B i j) (hsB:symm B)
    (happrox:approx A B d e ε):
    pair B e (1-(1-a)*Real.exp (-2*ε)) (1-(1-a)*Real.exp (-2*ε)):=by
  obtain ⟨hd,hA,hs,hu,hl⟩:=hpair
  have diagApprox (i:V):Real.exp (-ε)*d i≤e i∧e i≤Real.exp ε*d i:=by
    have hh:=happrox (fun j=>if j=i then 1 else 0)
    simpa [q_single,dq_single,hAZ i,hBZ i] using hh
  have he:∀i,0<e i:=fun i=>(mul_pos (Real.exp_pos _) (hd i)).trans_le (diagApprox i).1
  have hupper:upper B e (1-(1-a)*Real.exp (-2*ε)):=by
    intro x
    have h1:=dq_mono e (fun i=>Real.exp ε*d i) (fun i=>(diagApprox i).2) x
    rw [dq_scale] at h1
    have hx:=hu x
    have hy: (1-a)*dq d x≤dq d x-q A x:=by linarith
    have h2:=mul_le_mul_of_nonneg_left hy (Real.exp_nonneg (-ε))
    have h3:Real.exp (-ε)*((1-a)*dq d x)≤dq e x-q B x:=h2.trans (happrox x).1
    have hh:0≤(1-a)*Real.exp (-2*ε):=mul_nonneg (by linarith) (Real.exp_nonneg _)
    have h4:=mul_le_mul_of_nonneg_left h1 hh
    have h5:Real.exp (-2*ε)*Real.exp ε=Real.exp (-ε):=by rw [←Real.exp_add];congr 1;ring
    have h6:(1-a)*Real.exp (-2*ε)*Real.exp ε=(1-a)*Real.exp (-ε):=by rw [mul_assoc,h5]
    rw [←mul_assoc ((1-a)*Real.exp (-2*ε)),h6] at h4
    nlinarith
  refine ⟨he,hB,hsB,hupper,?_⟩
  intro x
  have hh:=upper_abs B e _ hB hupper x
  linarith [neg_le_abs (q B x)]
theorem loop_free_sparsified_step (A B:Matrix V V ℝ) (d e:V→ℝ) (α ε:ℝ)
    (ha:0<α) (ha1:α<1) (hε:0≤ε)
    (hpair:pair A d α α) (hBZ:∀i,B i i=0) (hB:∀i j,0≤B i j) (hsB:symm B)
    (happrox:approx (sqA A d) B d e ε):
    pair B e (nextAlpha α ε) (nextAlpha α ε):=by
  obtain ⟨hd,hA,hs,hu,hl⟩:=hpair
  obtain ⟨hp,hz,he⟩:=zero_diagonal_square A d α ha ha1 hd hs hA hu
  unfold nextAlpha
  apply approx_without_loops _ _ _ _ _ _ (_root_.sq_nonneg _) (by nlinarith) hε hp hz hBZ hB hsB
  intro x
  rw [he]
  exact happrox x
end
end LoopFree
#print axioms LoopFree.approx_without_loops
#print axioms LoopFree.loop_free_sparsified_step
