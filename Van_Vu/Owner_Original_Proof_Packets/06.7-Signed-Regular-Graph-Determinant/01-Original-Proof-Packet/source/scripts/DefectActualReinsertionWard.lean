import scripts.DefectActualInsertedEdgeMass
import scripts.DefectActualPunctureWard
/-! Exact physical reinsertion and one-column second moment. A small
left leg gives the sup gain; the right legs retain the original cross
Ward energies, including the formerly problematic own mate. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion Vu.DefectActualInsertedEdgeMass
namespace Vu.DefectActualReinsertionWard
variable {V:Type*} [Fintype V] [DecidableEq V] {n:ℕ}
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
local notation "sw" => Vu.DefectActualPairedEntryCap.swap
omit [Fintype V] in
theorem hermitian (f:I n→V):(edges f).IsHermitian:=by
  have hm : (sel f)ᴴ=(sel f).transpose:=by ext i j;simp [Matrix.conjTranspose_apply,sel]
  have hJ:(J₀:M (I n)).IsHermitian:=by
    ext i j
    by_cases he : sw i=j
    · have hh : sw j=i:=by rw [←he,swap_swap]
      simp [Matrix.conjTranspose_apply,Vu.DefectActualPairedEntryCap.J,he,hh]
    · have hh : sw j≠i:=fun h=>he ((swap_eq_iff j i).mp h).symm
      simp [Matrix.conjTranspose_apply,Vu.DefectActualPairedEntryCap.J,he,hh]
  have hw:=isHermitian_mul_mul_conjTranspose (sel f) hJ
  rwa [hm] at hw
theorem through (A B:M V) (f:I n→V) (x y:V):
    (A*edges f*B) x y=∑k,A x (f k)*B (f (sw k)) y:=by
  have hL(k:I n):(A*(sel f):Matrix V (I n) ℂ) x k=A x (f k):=by
    simp [Matrix.mul_apply,sel,mul_ite]
  have hR(k:I n):((sel f).transpose*B:Matrix (I n) V ℂ) k y=B (f k) y:=by
    simp [Matrix.mul_apply,Matrix.transpose_apply,sel,ite_mul]
  have hJ(C:Matrix (I n) V ℂ) (k:I n):((J₀:M (I n))*C:Matrix (I n) V ℂ) k y=C (sw k) y:=by
    simp [Matrix.mul_apply,Vu.DefectActualPairedEntryCap.J,ite_mul]
  have eq:A*edges f*B=(A*sel f:Matrix V (I n) ℂ)*((J₀:M (I n))*((sel f).transpose*B:Matrix (I n) V ℂ):Matrix (I n) V ℂ):=
    by simp only [edges,Matrix.mul_assoc]
  rw [eq,Matrix.mul_apply]
  simp only [hL,hJ,hR]
theorem add_law (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (x y:V):
    green (H+edges f) z x y=green H z x y-∑k,green H z x (f k)*green (H+edges f) z (f (sw k)) y:=by
  have hspec:spectralMatrix (H+edges f) z=spectralMatrix H z+edges f:=by unfold spectralMatrix;abel
  have hw:=Vu.CompressedGreenUpdate.resolvent_left_explicit (spectralMatrix H z) (edges f)
    (green H z) (green (H+edges f) z)
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (spectralMatrix_isUnit H hH z hz)))
    (by rw [←hspec];exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (spectralMatrix_isUnit _ (hH.add (hermitian f)) z hz)))
  have he:=congrArg (fun A:M V=>A x y) hw
  change green (H+edges f) z x y=green H z x y-(green H z*edges f*green (H+edges f) z) x y at he
  simpa only [through] using he

theorem actual_bound (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (x y:V)
    (h:ℂ) (ε δ:ℝ) (hδ:0≤δ) (hh:‖h‖+(Fintype.card (I n):ℝ)*ε≤7/8)
    (hk:∀i j,‖green H z (f i) (f j)-(h • (1:M (I n))) i j‖≤ε) (hx:∀k,‖green H z x (f k)‖≤δ):
    ‖green (H+edges f) z x y-green H z x y‖^2≤64*(Fintype.card (I n):ℝ)*δ^2*(∑k,‖green H z (f k) y‖^2):=by
  let A:=fun k=>green (H+edges f) z (f k) y
  let B:=fun k=>green H z (f k) y
  have hA:=contract (box f (green H z)) A B _ hh
    (columns _ h ε (by simpa only [box_entry] using hk)) (fun k=>by simpa [A,B,box_entry] using add_law H hH z hz f (f k) y)
  have ha:=add_law H hH z hz f x y
  have he:green (H+edges f) z x y-green H z x y= -∑k,green H z x (f k)*A (sw k):=by dsimp only [A];rw [ha];abel
  have hb : ‖green (H+edges f) z x y-green H z x y‖≤8*δ*(∑k,‖B k‖):=by
    rw [he,norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑k,δ*‖A (sw k)‖:=Finset.sum_le_sum (fun k _=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hx k) (norm_nonneg _))
      _=δ*(∑k,‖A k‖):=by rw [←Finset.mul_sum,sum_swap (fun k=>‖A k‖)]
      _≤_:= (mul_le_mul_of_nonneg_left hA hδ).trans_eq (by ring)
  have hpow:=pow_le_pow_left₀ (norm_nonneg _) hb 2
  have ht:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun k=>‖B k‖)
  rw [Finset.card_univ] at ht
  rw [mul_pow] at hpow
  exact hpow.trans ((mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by dsimp only [B];ring))
#print axioms through
#print axioms add_law
#print axioms actual_bound
end Vu.DefectActualReinsertionWard
