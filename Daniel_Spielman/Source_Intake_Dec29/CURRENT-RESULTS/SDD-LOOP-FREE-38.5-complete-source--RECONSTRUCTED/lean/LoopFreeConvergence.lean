import LoopFreeApprox
open Finset Matrix
open scoped BigOperators
namespace LoopFree
noncomputable section
def gapStep (g ε:ℝ):ℝ:=(2*g-g^2)*Real.exp (-2*ε)
lemma gap_eq (a ε:ℝ):1-nextAlpha a ε=gapStep (1-a) ε:=by unfold nextAlpha gapStep;ring
lemma gap_range (g ε:ℝ) (hg:0<g) (hg1:g≤1) (he:0≤ε):0<gapStep g ε∧gapStep g ε≤1:=by
  unfold gapStep
  have hp:0<2*g-g^2:=by nlinarith [mul_pos hg (show 0<2-g by linarith)]
  have h1:2*g-g^2≤1:=by nlinarith [_root_.sq_nonneg (1-g)]
  exact ⟨mul_pos hp (Real.exp_pos _),by nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith: -2*ε≤0)) hp.le]⟩
lemma exp_lower (ε:ℝ) (he:ε≤1/20):9/10≤Real.exp (-2*ε):=by linarith [Real.add_one_le_exp (-2*ε)]
lemma gap_growth (g ε:ℝ) (hg:0≤g) (hg1:g≤1/2) (he:ε≤1/20):4/3*g≤gapStep g ε:=by
  unfold gapStep
  have hb:0≤2*g-g^2:=by nlinarith
  have hh:=mul_le_mul_of_nonneg_left (exp_lower ε he) hb
  nlinarith [mul_nonneg hg (show 0≤1/2-g by linarith)]
lemma gap_half (g ε:ℝ) (hg:1/2≤g) (hg1:g≤1) (he:ε≤1/20):27/40≤gapStep g ε:=by
  unfold gapStep
  have hb:3/4≤2*g-g^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0≤3/2-g by linarith)]
  have hh:=mul_le_mul_of_nonneg_left (exp_lower ε he) (by linarith:0≤2*g-g^2)
  nlinarith
lemma gap_three_quarters (g ε:ℝ) (hg:27/40≤g) (hg1:g≤1) (he:ε≤1/20):3/4≤gapStep g ε:=by
  unfold gapStep
  have hb:(2*(27/40)-(27/40)^2:ℝ)≤2*g-g^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0≤2-(27/40:ℝ)-g by linarith)]
  have hh:=mul_le_mul_of_nonneg_left (exp_lower ε he) (by linarith:0≤2*g-g^2)
  nlinarith
theorem geometric_terminal (g ε:ℕ→ℝ)
    (h0:0<g 0) (h01:g 0≤1) (he:∀i,0≤ε i∧ε i≤1/20) (hrec:∀i,g (i+1)=gapStep (g i) (ε i))
    (K:ℕ) (hK:1/2≤(4/3:ℝ)^K*g 0):
    ∃ i≤K+2,3/4≤g i:=by
  have hr (i:ℕ):0<g i∧g i≤1:=by
    induction i with
    | zero=>exact ⟨h0,h01⟩
    | succ i ih=>rw [hrec];exact gap_range _ _ ih.1 ih.2 (he i).1
  have hex:∃ i≤K,1/2≤g i:=by
    by_contra! hfalse
    have hbound (i:ℕ) (hi:i≤K): (4/3:ℝ)^i*g 0≤g i:=by
      induction i with
      | zero=>simp
      | succ i ih=>
        rw [hrec,pow_succ]
        have hh:=gap_growth (g i) (ε i) (hr i).1.le (hfalse i (by omega)).le (he i).2
        have hhh:=mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num:0≤(4/3:ℝ))
        nlinarith
    have hb:=hbound K le_rfl
    exact (not_le_of_gt (hfalse K le_rfl)) (hK.trans hb)
  obtain ⟨i,hi,hgi⟩:=hex
  have h1:27/40≤g (i+1):=by rw [hrec];exact gap_half _ _ hgi (hr i).2 (he i).2
  have h2:3/4≤g (i+2):=by
    rw [show i+2=i+1+1 by omega,hrec]
    exact gap_three_quarters _ _ h1 (hr (i+1)).2 (he (i+1)).2
  exact ⟨i+2,by omega,h2⟩
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem terminal_diagonal (A:Matrix V V ℝ) (d:V→ℝ) (a:ℝ) (hp:pair A d a a) (ha:a≤1/4):
    ∀ x,(3/4:ℝ)*dq d x≤dq d x-q A x∧dq d x-q A x≤(5/4:ℝ)*dq d x:=by
  obtain ⟨hd,hA,hs,hu,hl⟩:=hp
  intro x
  have hn:0≤dq d x:=sum_nonneg fun i _=>mul_nonneg (hd i).le (_root_.sq_nonneg _)
  have h1:=hu x
  have h2:=hl x
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ha) hn]
end
end LoopFree
#print axioms LoopFree.geometric_terminal
#print axioms LoopFree.terminal_diagonal
