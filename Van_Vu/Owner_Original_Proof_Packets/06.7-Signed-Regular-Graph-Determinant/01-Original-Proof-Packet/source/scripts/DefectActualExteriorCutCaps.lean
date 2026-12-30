import scripts.DefectActualWholeCutLeg
import scripts.DefectActualChartRemoteMinor
/-! All mixed rows entering the physical matching reinsertion. The
deletion primitive controls both ordered exterior legs without assuming
symmetry of offdiagonal estimates, and controls the old-neighbor block
after all jd remote edges are cut. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualWholeCutLeg Vu.DefectActualReinsertionWard
namespace Vu.DefectActualExteriorCutCaps
variable {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ}
local notation "sw" =>Vu.DefectActualPairedEntryCap.swap
theorem left_cut_law (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (x y:V):
    green (H-edges f) z x y=green H z x y+
      ∑k,green H z x (f k)*green (H-edges f) z (f (sw k)) y:=by
  have hs:spectralMatrix (H-edges f) z=spectralMatrix H z-edges f:=by unfold spectralMatrix;abel
  have h:=Vu.CompressedGreenUpdate.resolvent_left_explicit (spectralMatrix H z) (-edges f) (green H z) (green (H-edges f) z)
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (spectralMatrix_isUnit H hH z hz)))
    (by rw [←sub_eq_add_neg,←hs];exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (spectralMatrix_isUnit _ (hH.sub (hermitian f)) z hz)))
  rw [Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add] at h
  simpa only [Matrix.add_apply,through] using congrArg (fun A:M V=>A x y) h
theorem sum_pair (a b:I n→ℂ) (A B:ℝ) (_hB:0≤B) (ha:∀k,‖a k‖≤A) (hb:∀k,‖b k‖≤B):
    ‖∑k,a k*b k‖≤(Fintype.card (I n):ℝ)*A*B:=by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun k _=>show ‖a k*b k‖≤A*B by
    rw [norm_mul];exact mul_le_mul (ha k) (hb k) (norm_nonneg _) ((norm_nonneg (a k)).trans (ha k)))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
theorem cuts (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (x y:V) (k:I n)
    (δ:ℝ) (hδ:0≤δ) (hb:∀s t,‖green (H-edges f) z (f s) (f t)‖≤2)
    (hx:∀s,‖green H z x (f s)‖≤δ) (hy:∀s,‖green H z (f s) y‖≤δ):
    let c:ℝ:=Fintype.card (I n)
    ‖green (H-edges f) z x (f k)‖≤(1+2*c)*δ ∧ ‖green (H-edges f) z (f k) y‖≤(1+2*c)*δ ∧
     ‖green (H-edges f) z x y-green H z x y‖≤c*(1+2*c)*δ^2:=by
  let c:ℝ:=Fintype.card (I n)
  have hl(s:I n):‖green (H-edges f) z x (f s)‖≤(1+2*c)*δ:=by
    rw [left_cut_law H hH z hz f x (f s)]
    exact ((norm_add_le _ _).trans (add_le_add (hx s)
      (sum_pair _ _ δ 2 (by norm_num) hx (fun a=>hb (sw a) s)))).trans_eq (by dsimp [c];ring)
  have hr(s:I n):‖green (H-edges f) z (f s) y‖≤(1+2*c)*δ:=by
    rw [cut_law H hH z hz f (f s) y]
    exact ((norm_add_le _ _).trans (add_le_add (hy s)
      (sum_pair _ _ 2 δ hδ (fun a=>hb s a) (fun a=>hy (sw a))))).trans_eq (by dsimp [c];ring)
  refine ⟨hl k,hr k,?_⟩
  rw [left_cut_law H hH z hz f x y,add_sub_cancel_left]
  exact (sum_pair _ _ δ ((1+2*c)*δ) (by dsimp [c];positivity) hx (fun a=>hr (sw a))).trans_eq (by dsimp [c];ring)
#print axioms left_cut_law
#print axioms cuts
end Vu.DefectActualExteriorCutCaps
