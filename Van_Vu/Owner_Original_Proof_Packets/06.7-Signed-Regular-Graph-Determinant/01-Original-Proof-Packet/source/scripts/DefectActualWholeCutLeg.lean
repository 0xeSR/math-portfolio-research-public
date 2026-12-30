import scripts.DefectActualNeighborLegWard
import scripts.DefectActualRemoteJetEnergy
import scripts.DefectActualReinsertionWard
/-! The true root-punctured-to-old-neighbor Ward leg survives *all*
remote cuts simultaneously. Apply the inverse-direction resolvent
identity: it involves the capped cut block and the original minor Ward
column, never a conditional Ward assertion for selected cut marks. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualRemoteRemainderMoment Vu.DefectActualRemoteProfileMoment Vu.DefectActualReinsertionWard
  Vu.DefectActualRemoteJetEnergy Vu.DefectActualSpectralLog Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualInsertedEdgeMass Vu.DefectActualNeighborLegWard
namespace Vu.DefectActualWholeCutLeg
variable {V:Type*} [Fintype V] [DecidableEq V] {n N d:ℕ}
local notation "sw" => Vu.DefectActualPairedEntryCap.swap
theorem cut_law (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (x y:V):
    green (H-edges f) z x y=green H z x y+
      ∑k,green (H-edges f) z x (f k)*green H z (f (sw k)) y:=by
  have hx:=add_law (H-edges f) (hH.sub (hermitian f)) z hz f x y
  rw [sub_add_cancel] at hx;linear_combination -hx
theorem per_leg (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V) (y:V) (i:I n)
    (hc:∀k t,‖green (H-edges f) z (f k) (f t)‖≤2):
    ‖green (H-edges f) z (f i) y‖^2≤9*(Fintype.card (I n):ℝ)*(∑k,‖green H z (f k) y‖^2):=by
  let a:=fun k:I n=>‖green H z (f k) y‖
  have hb:‖green (H-edges f) z (f i) y‖≤3*∑k,a k:=by
    rw [cut_law H hH z hz f (f i) y]
    refine (norm_add_le _ _).trans ?_
    have h₁:‖green H z (f i) y‖≤∑k,a k:=Finset.single_le_sum (f:=a) (fun k _=>norm_nonneg (green H z (f k) y)) (Finset.mem_univ i)
    have h₂:‖∑k,green (H-edges f) z (f i) (f k)*green H z (f (sw k)) y‖≤2*∑k,a k:=by
      refine (norm_sum_le _ _).trans ?_
      calc
        _≤∑k,2*a (sw k):=Finset.sum_le_sum (fun k _=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hc i k) (norm_nonneg _))
        _=_:=by rw [←Finset.mul_sum,sum_swap a]
    linarith
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hsum:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a)
  rw [mul_pow] at hsq;rw [Finset.card_univ] at hsum
  exact hsq.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg (3:ℝ))).trans_eq (by dsimp [a];ring))

def score (G:Graph N d) (T:Set (Fin N)) (z:ℂ) (y:(Tᶜ:Set (Fin N))) (E:sample G n→Prop) (i:I n) (e:sample G n):ℝ:=
  if he:kept G T e then if E e then
    ‖green (principal G T-edges (keptSite G T e he)) z (keptSite G T e he i) y‖^2 else 0 else 0
theorem actual (G:Graph N d) (hd:0<d) (hN:0<N) (T:Set (Fin N)) (z m h:ℂ) (hz:0<z.im)
    (y:(Tᶜ:Set (Fin N))) (ε:ℝ) (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε) (hs:8*(Fintype.card (I n):ℝ)*ε≤1)
    (E:sample G n→Prop) (he:∀e,(hk:kept G T e)→E e→∀a b,
      ‖green (principal G T) z (keptSite G T e hk a) (keptSite G T e hk b)-K₀ m h a b‖≤ε) (i:I n):
    (𝔼 e:sample G n,score G T z y E i e)≤
      9*(Fintype.card (I n):ℝ)^2*((green (principal G T) z y y).im/z.im/(N:ℝ)):=by
  let A:=9*(Fintype.card (I n):ℝ)
  have hA:0≤A:=by unfold A;positivity
  let F:=fun e:sample G n=>if hk:kept G T e then if E e then
    ∑ k:I n,‖green (principal G T) z (keptSite G T e hk k) y‖^2 else 0 else 0
  have hrow(e:sample G n):score G T z y E i e≤A*F e:=by
    by_cases hk:kept G T e
    · by_cases hE:E e
      · simp only [score,F,dif_pos hk,if_pos hE]
        let H:=principal G T;let f:=keptSite G T e hk
        have hH:H.IsHermitian:=(shifted_adjacency_hermitian G).submatrix _
        have hp:=cap_of_stability (box f (green (H-edges f) z)) (box f (green H z)) m h ε hh ht hε hs
          (actual_equation H hH z hz f) (by simpa only [H,f,box_entry] using he e hk hE)
        exact per_leg H hH z hz f y i (by simpa only [box_entry] using hp)
      · simp only [score,F,dif_pos hk,if_neg hE,mul_zero,le_refl]
    · simp only [score,F,dif_neg hk,mul_zero,le_refl]
  have hw:=Finset.expect_le_expect (s:=Finset.univ) (fun e _=>hrow e)
  rw [←Finset.mul_expect] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left (actual_column G hd hN T z hz y E) hA).trans_eq (by dsimp [A];ring))
#print axioms cut_law
#print axioms actual
end Vu.DefectActualWholeCutLeg
