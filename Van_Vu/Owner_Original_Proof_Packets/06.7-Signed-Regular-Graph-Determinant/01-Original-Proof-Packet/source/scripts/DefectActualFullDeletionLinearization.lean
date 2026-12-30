import scripts.DefectActualPairedLipschitz
import scripts.DefectActualManyEdgeCompletion
/-! One deterministic identity treats all ten entries, including within
pairs: if B is the true deleted compression and A is the true compression
before deletion, the first change at the scalar tree is T(A-A0)T.
The explicit sharp error is linear in the *actual* mark fluctuations
times the small source envelope; no supremum substituted for both factors. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualPairedLipschitz
 Vu.DefectActualManyEdgeCompletion
namespace Vu.DefectActualFullDeletionLinearization
abbrev Block:=M (I 2)
def score (V:Block):ℝ:=∑i,∑j,‖V i j‖
theorem entry (V:Block) (i j:I 2):‖V i j‖≤score V:=
    (Finset.single_le_sum (f:=fun k:I 2=>‖V i k‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun k:I 2=>∑l,‖V k l‖) (fun _ _=>by positivity) (Finset.mem_univ i))
theorem exact_jet (D A:Block) (m h:ℂ) (ht:h*(1+m*h)=m) (hD:D=A+A*Vu.DefectActualPairedEntryCap.J*D):
    let V:=A-K₀ m h;let D₀:=h • (1:Block);let U:=T h
    D-D₀-U*V*U=U*V*Vu.DefectActualPairedEntryCap.J*(D-D₀):=by
  intro V D₀ U
  have hT:=precondition D A _ (T h) Vu.DefectActualPairedEntryCap.J hD (tree_precondition m h ht)
  have hd:D-D₀=U*V+U*V*Vu.DefectActualPairedEntryCap.J*D:=by
    dsimp only [V,U,D₀];rw [←tree_image m h ht]
    calc
      _=(T h*A+(T h*(A-K₀ m h)*Vu.DefectActualPairedEntryCap.J)*D)-T h*K₀ m h:=congrArg (·-T h*K₀ m h) hT
      _=T h*(A-K₀ m h)+(T h*(A-K₀ m h)*Vu.DefectActualPairedEntryCap.J)*D:=by simp only [Matrix.mul_sub];abel
  have hJ0:1+Vu.DefectActualPairedEntryCap.J*D₀=U:=by simp [D₀,U,T,Matrix.mul_smul]
  have hup:U*V*U=U*V+U*V*Vu.DefectActualPairedEntryCap.J*D₀:=by calc
    _=U*V*(1+Vu.DefectActualPairedEntryCap.J*D₀):=congrArg (U*V*·) hJ0.symm
    _=_:=by noncomm_ring
  calc
    _=(U*V+U*V*Vu.DefectActualPairedEntryCap.J*D)-(U*V+U*V*Vu.DefectActualPairedEntryCap.J*D₀):=congrArg₂ (·-·) hd hup
    _=_:=by noncomm_ring
theorem remainder (D A:Block) (m h:ℂ) (E:ℝ) (hm:‖m‖≤1) (hh:‖h‖≤1) (ht:h*(1+m*h)=m)
    (hE:0≤E) (hs:E≤1/16) (hD:D=A+A*Vu.DefectActualPairedEntryCap.J*D) (ha:∀i j,‖A i j-K₀ m h i j‖≤E) (i j:I 2):
    let V:=A-K₀ m h;let D₀:=h • (1:Block)
    ‖((D-D₀-T h*V*T h):Block) i j‖≤2064*E*score V:=by
  intro V D₀;rw [exact_jet D A m h ht hD]
  let B:=T h*V*Vu.DefectActualPairedEntryCap.J; let X:=D-D₀
  change ‖(B*X) i j‖≤_
  have hscore:0≤score V:=by unfold score;positivity
  have hB (k:I 2):‖B i k‖≤2*score V:=by
    change ‖((T h*V*Vu.DefectActualPairedEntryCap.J):Block) i k‖≤_;rw [mul_J,T_mul]
    apply (norm_add_le ..).trans;rw [norm_mul]
    have h₁:=entry V i (swap k);have h₂:=entry V (swap i) (swap k)
    have h₃:‖h‖*‖V (swap i) (swap k)‖≤score V:=(mul_le_of_le_one_left (norm_nonneg _) hh).trans h₂
    linarith only [h₁,h₃]
  have hX(k:I 2):‖X k j‖≤258*E:=literal_lipschitz D A m h E (by omega) hh hm ht hE hs hD ha k j
  rw [Matrix.mul_apply];apply (norm_sum_le ..).trans
  calc
    _≤∑_k:I 2,(2*score V)*(258*E):=by
      apply Finset.sum_le_sum;intro k _;rw [norm_mul];exact mul_le_mul (hB k) (hX k) (norm_nonneg _) (by positivity)
    _=2064*E*score V:=by simp [I];ring
#print axioms exact_jet
#print axioms remainder
end Vu.DefectActualFullDeletionLinearization
