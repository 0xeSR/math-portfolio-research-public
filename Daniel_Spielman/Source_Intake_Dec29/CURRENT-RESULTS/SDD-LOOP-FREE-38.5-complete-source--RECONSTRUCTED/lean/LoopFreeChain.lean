import LoopFreeConvergence
open Finset Matrix
open scoped BigOperators
namespace LoopFree
noncomputable section
lemma alpha_range (a ε:ℝ) (ha:0<a) (ha1:a<1) (he:0≤ε):0<nextAlpha a ε∧nextAlpha a ε<1:=by
  have hgap:0<1-a^2:=by nlinarith
  have hex:Real.exp (-2*ε)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have hmul:=mul_le_mul_of_nonneg_left hex hgap.le
  unfold nextAlpha
  constructor
  · nlinarith
  · linarith [mul_pos hgap (Real.exp_pos (-2*ε))]
def alphaSeq (a:ℝ) (ε:ℕ→ℝ):ℕ→ℝ
  | 0=>a
  | n+1=>nextAlpha (alphaSeq a ε n) (ε n)
variable {V:Type*} [Fintype V] [DecidableEq V]
/-- Actual zero-diagonal approximate inverse chain: no hypothesis relating
successive diagonals D_i and D_{i+1} is needed. The approximation is exactly
between D_{i+1}-A_{i+1} and D_i-A_i D_i⁻¹ A_i. -/
theorem chain_to_diagonal (A:ℕ→Matrix V V ℝ) (d:ℕ→V→ℝ) (ε:ℕ→ℝ) (a:ℝ)
    (ha:0<a) (ha1:a<1) (h0:pair (A 0) (d 0) a a)
    (he:∀i,0≤ε i∧ε i≤1/20)
    (hzero:∀i j,A (i+1) j j=0) (hn:∀i j l,0≤A (i+1) j l) (hs:∀i,symm (A (i+1)))
    (happrox:∀i,approx (sqA (A i) (d i)) (A (i+1)) (d i) (d (i+1)) (ε i))
    (K:ℕ) (hK:1/2≤(4/3:ℝ)^K*(1-a)):
    (∀i,pair (A i) (d i) (alphaSeq a ε i) (alphaSeq a ε i))∧
    ∃i≤K+2,∀x,(3/4:ℝ)*dq (d i) x≤dq (d i) x-q (A i) x∧
      dq (d i) x-q (A i) x≤(5/4:ℝ)*dq (d i) x:=by
  have hr (i:ℕ):0<alphaSeq a ε i∧alphaSeq a ε i<1:=by
    induction i with
    | zero=>exact ⟨ha,ha1⟩
    | succ i ih=>exact alpha_range _ _ ih.1 ih.2 (he i).1
  have hp (i:ℕ):pair (A i) (d i) (alphaSeq a ε i) (alphaSeq a ε i):=by
    induction i with
    | zero=>exact h0
    | succ i ih=>
      exact loop_free_sparsified_step _ _ _ _ _ _ (hr i).1 (hr i).2 (he i).1 ih (hzero i) (hn i) (hs i) (happrox i)
  refine ⟨hp,?_⟩
  have hg:∀i,1-alphaSeq a ε (i+1)=gapStep (1-alphaSeq a ε i) (ε i):=fun i=>gap_eq _ _
  obtain ⟨i,hi,hg'⟩:=geometric_terminal (fun i=>1-alphaSeq a ε i) ε
    (by change 0<1-a;linarith) (by change 1-a≤1;linarith) he hg K hK
  exact ⟨i,hi,terminal_diagonal _ _ _ (hp i) (by linarith)⟩
end
end LoopFree
#print axioms LoopFree.chain_to_diagonal
