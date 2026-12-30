import scripts.DefectActualRootInverseCap
/-! Two ends from the same remote edge need not be independent.
On the actual separated event cap only the first leg, then apply Ward to
the other uniform endpoint without conditioning it. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEdgeWard Vu.DefectActualPunctureWard Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectActualSpectralLog Vu.DefectOrientedCovariance
namespace Vu.DefectActualSameEdgePuncture
variable {N d : ℕ}
theorem actual_single_puncture (g : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd : 0<d)
    (T : Set (Fin N)) (z : ℂ) (hz : 0<z.im) (B C δ : ℝ) (hB : 0≤B)
    (hb : ∀u v:T,‖((green (g.val.adjMatrix ℂ) z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N))⁻¹ u v‖≤B)
    (hc : ∀u:T,(green (g.val.adjMatrix ℂ) z u.val u.val).im≤C)
    (E : OrientedEdge g→Prop) (i j : Bool)
    (hcap : ∀e, E e → ∀u:T, ‖green (g.val.adjMatrix ℂ) z (endpoint i e.1 e.2.val) u.val‖ ≤ δ) :
    let H:=g.val.adjMatrix ℂ
    (𝔼 e : OrientedEdge g, if E e then
      ‖green H z (endpoint i e.1 e.2.val) (endpoint j e.1 e.2.val)-
        maskedDeletedGreen H T z (endpoint i e.1 e.2.val) (endpoint j e.1 e.2.val)‖^2 else 0)≤
      (Fintype.card (T×T):ℝ)^2*B^2*δ^2*(C/z.im)/(N:ℝ):=by
  dsimp only
  let H:=g.val.adjMatrix ℂ
  let p:=fun (k:Bool) (e:OrientedEdge g)=>endpoint k e.1 e.2.val
  let b:=fun (t:T×T) (e:OrientedEdge g)=>‖green H z t.2.val (p j e)‖^2
  let c:=(Fintype.card (T×T):ℝ)*B^2
  have h0 : 0≤c:=by dsimp [c];positivity
  have he (e:OrientedEdge g) : (if E e then
      ‖green H z (p i e) (p j e)-maskedDeletedGreen H T z (p i e) (p j e)‖^2 else 0) ≤
      c*δ^2*(∑t:T×T,b t e):=by
    by_cases h:E e
    · rw [if_pos h]
      have h1:=(pow_le_pow_left₀ (norm_nonneg _) (maskedDeletedGreen_difference_bound H
        (shifted_adjacency_hermitian g) T z hz (p i e) (p j e)) 2).trans
        (scalar T H z B hB hb (p i e) (p j e))
      refine h1.trans ?_
      change c*(∑t:T×T,‖green H z (p i e) t.1.val‖^2*b t e)≤c*δ^2*(∑t:T×T,b t e)
      rw [mul_assoc c,Finset.mul_sum _ _ (δ^2)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun (t : T×T) _=>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcap e h t.1) 2) (show 0≤b t e from sq_nonneg _))) h0
    · rw [if_neg h];exact mul_nonneg (mul_nonneg h0 (sq_nonneg δ)) (Finset.sum_nonneg (fun t _=>sq_nonneg _))
  have hp (t:T×T) : (𝔼 e:OrientedEdge g,b t e)≤(C/z.im)/(N:ℝ):=by
    change (𝔼 e:OrientedEdge g,(fun a=>‖green H z t.2.val a‖^2) (endpoint j e.1 e.2.val))≤_
    rw [one_endpoint_real g hd (fun a=>‖green H z t.2.val a‖^2) j,ward_identity H (shifted_adjacency_hermitian g) z hz]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hc _) hz.le) (by positivity)
  calc
    _≤𝔼 e:OrientedEdge g,c*δ^2*(∑t:T×T,b t e):=Finset.expect_le_expect (fun e _=>he e)
    _=c*δ^2*(∑t:T×T,𝔼 e:OrientedEdge g,b t e):=by
      rw [←Finset.mul_expect];congr 1
      simp only [Fintype.expect_eq_sum_div_card,Finset.sum_div]
      rw [Finset.sum_comm]
    _≤c*δ^2*(∑_:T×T,(C/z.im)/(N:ℝ)):=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun t _=>hp t)) (mul_nonneg h0 (sq_nonneg δ))
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,c];ring
#print axioms actual_single_puncture
end Vu.DefectActualSameEdgePuncture
