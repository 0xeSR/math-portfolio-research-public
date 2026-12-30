import scripts.DefectActualSingleEdgeWard
import LocalLaw.PrincipalDeletionWard
import Mathlib.Algebra.Order.Chebyshev
/-! Puncturing one or two roots without producing a spurious eta⁻¹
isolated coordinate. Independent remote edges give a double Ward gain
for the actual physical minor, even if their use will later be restricted
to a common event. No conditioning on their endpoints here. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEdgeWard Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint
  Vu.DefectActualSpectralLog Vu.DefectOrientedCovariance
namespace Vu.DefectActualPunctureWard
variable {N d : ℕ}
theorem square_sum (ι : Type*) [Fintype ι] (F : ι→ℂ) :
    ‖∑ a,F a‖^2 ≤ (Fintype.card ι:ℝ)*(∑ a,‖F a‖^2):=by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (by simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun a=>‖F a‖))

theorem scalar (T : Set (Fin N)) (H : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (B : ℝ)
    (_hB : 0≤B) (hb : ∀ u v:T,‖((green H z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N))⁻¹ u v‖≤B)
    (i j : Fin N) :
    ‖principalSchurCorrection H T z i j‖^2≤
      (Fintype.card (T×T):ℝ)*B^2*(∑ t:T×T, ‖green H z i t.1.val‖^2*‖green H z t.2.val j‖^2) :=by
  let A:=((green H z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N))⁻¹
  let F:=fun t:T×T=>green H z i t.1.val*A t.1 t.2*green H z t.2.val j
  have he : principalSchurCorrection H T z i j=∑t,F t:=by
    simp only [principalSchurCorrection,Matrix.mul_apply,Matrix.submatrix_apply,Fintype.sum_prod_type,
      Finset.sum_mul,F,A,id_eq]
    rw [Finset.sum_comm]
  have hp (t:T×T):‖F t‖^2≤B^2*(‖green H z i t.1.val‖^2*‖green H z t.2.val j‖^2):=by
    simp only [F,norm_mul,mul_pow]
    have h0:=pow_le_pow_left₀ (norm_nonneg _) (hb t.1 t.2) 2
    change ‖green H z i t.1.val‖^2*‖A t.1 t.2‖^2*‖green H z t.2.val j‖^2≤_
    calc
      _≤‖green H z i t.1.val‖^2*B^2*‖green H z t.2.val j‖^2:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (by positivity)) (by positivity)
      _=_:=by ring
  rw [he,mul_assoc,Finset.mul_sum]
  exact (square_sum _ F).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun t _=>hp t)) (Nat.cast_nonneg _))

theorem rearrange (S V : Type*) [Fintype S] [Fintype V] (a b : S→V→ℝ):
    (∑ i,∑ j,∑ s:S,a s i*b s j)=∑ s:S,(∑ i,a s i)*(∑ j,b s j):=by
  calc
    _=∑ i:V,∑ s:S,∑ j:V,a s i*b s j:=by
      apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
    _=∑ s:S,∑ i:V,∑ j:V,a s i*b s j:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem squared_puncture (T : Set (Fin N)) (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (z : ℂ) (hz : 0<z.im) (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hb : ∀ u v:T,‖((green H z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N))⁻¹ u v‖≤B)
    (hc : ∀u:T,(green H z u.val u.val).im≤C) :
    (∑ i,∑ j,‖green H z i j-maskedDeletedGreen H T z i j‖^2) ≤
      (Fintype.card (T×T):ℝ)^2*B^2*(C/z.im)^2:=by
  let a:=fun (t:T×T) (i:Fin N)=>‖green H z i t.1.val‖^2
  let b:=fun (t:T×T) (j:Fin N)=>‖green H z t.2.val j‖^2
  let c:=(Fintype.card (T×T):ℝ)*B^2
  have hpt (i j : Fin N) : ‖green H z i j-maskedDeletedGreen H T z i j‖^2≤c*(∑t:T×T,a t i*b t j):=
    (pow_le_pow_left₀ (norm_nonneg _) (maskedDeletedGreen_difference_bound H hH T z hz i j) 2).trans
      (scalar T H z B hB hb i j)
  have hpair (t:T×T) : (∑i,a t i)*(∑j,b t j)≤(C/z.im)^2:=by
    dsimp only [a,b]
    rw [ward_identity_column H hH z hz,ward_identity H hH z hz,pow_two]
    exact mul_le_mul (div_le_div_of_nonneg_right (hc _) hz.le) (div_le_div_of_nonneg_right (hc _) hz.le)
      (by rw [←ward_identity H hH z hz];exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)
  calc
    _≤∑ i,∑ j,c*(∑t:T×T,a t i*b t j):=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hpt i j))
    _=c*(∑t:T×T,(∑ i,a t i)*(∑ j,b t j)):=by simp only [←Finset.mul_sum,rearrange]
    _≤c*(∑_:T×T,(C/z.im)^2):=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun t _=>hpair t)) (by dsimp [c];positivity)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,c];ring

theorem actual_iid_puncture (g : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd : 0<d) (T : Set (Fin N))
    (z : ℂ) (hz : 0<z.im) (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hb : ∀u v:T,‖((green (g.val.adjMatrix ℂ) z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N))⁻¹ u v‖≤B)
    (hc : ∀u:T,(green (g.val.adjMatrix ℂ) z u.val u.val).im≤C) (i j : Bool) :
    let H:=g.val.adjMatrix ℂ
    (𝔼 e : OrientedEdge g,𝔼 f : OrientedEdge g,
      ‖green H z (endpoint i e.1 e.2.val) (endpoint j f.1 f.2.val)-
        maskedDeletedGreen H T z (endpoint i e.1 e.2.val) (endpoint j f.1 f.2.val)‖^2)≤
      (Fintype.card (T×T):ℝ)^2*B^2*(C/z.im)^2/(N:ℝ)/(N:ℝ):=by
  dsimp only
  rw [iid_endpoints_real g hd (fun x y=>‖green (g.val.adjMatrix ℂ) z x y-
     maskedDeletedGreen (g.val.adjMatrix ℂ) T z x y‖^2) i j]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (squared_puncture T _ (shifted_adjacency_hermitian g) z hz B C hB hC hb hc) (by positivity)) (by positivity)
#print axioms squared_puncture
#print axioms actual_iid_puncture
end Vu.DefectActualPunctureWard
