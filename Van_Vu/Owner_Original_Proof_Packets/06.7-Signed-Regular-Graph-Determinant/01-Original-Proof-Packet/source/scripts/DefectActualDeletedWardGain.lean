import scripts.DefectActualFourTerminalFactor
import scripts.DefectActualOrdinaryBoundaryFlux
import Mathlib.Algebra.Order.Chebyshev
/-! A literal annealed Ward gain for within-old-edge entries after both
edges are deleted. The only remaining analytic assumptions are a bounded
two-site inverse on the actual local good chart and a graph-wide cap.
There is no assumed covariance estimate on that within-edge quantity. -/
noncomputable section
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualFourTerminalFactor Vu.DefectActualDeletedPairComparison
  Vu.DefectActualRegularSwitchLaw Vu.DefectUniformGraphEndpoint Vu.DefectActualOrdinaryBoundaryFlux
  Vu.DefectActualWeightedCross Vu.DefectActualSimpleSwitchRatio Vu.DefectActualEdgeWard
  Vu.DefectActualEdgeResolventMoments Vu.DefectOrientedCovariance
namespace Vu.DefectActualDeletedWardGain
variable {N d : ℕ}
def pos (a b : Fin N) (i : Fin 2):Fin N:=if i=0 then a else b
theorem blk_entry (a b c e : Fin N) (K : Matrix (Fin N) (Fin N) ℂ) (i k : Fin 2) :
    blk (selector a b) K (selector c e) i k=K (pos a b i) (pos c e k) := by
  classical
  simp only [blk,Matrix.mul_apply,Matrix.transpose_apply,selector,pos,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem compressed_entry (L X R : B2) (i k : Fin 2) (B : ℝ) (hB : 0≤B)
    (hL : ∀ a,‖L i a‖≤B) (hR : ∀ b,‖R b k‖≤B) :
   ‖(L*X*R) i k‖^2≤4*B^4*(∑ a,∑ b,‖X a b‖^2) := by
  have hz : (L*X*R) i k = ∑ p : Fin 2 × Fin 2,L i p.1*X p.1 p.2*R p.2 k := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply,Finset.sum_mul,Fin.sum_univ_two]
    ring
  have he : ‖(L*X*R) i k‖≤B^2*∑ p : Fin 2 × Fin 2,‖X p.1 p.2‖ := by
    rw [hz,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro p _
    rw [norm_mul,norm_mul]
    calc
      _≤B*‖X p.1 p.2‖*B:=(mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hR _) (mul_nonneg hB (norm_nonneg _)))
      _=_:=by ring
  have hc := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun p : Fin 2 × Fin 2=>‖X p.1 p.2‖)
  have hc' : (∑ p : Fin 2 × Fin 2,‖X p.1 p.2‖)^2≤4*(∑ a,∑ b,‖X a b‖^2) :=by
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat,Fintype.sum_prod_type]
      using hc
  calc
    _≤(B^2*(∑ p : Fin 2 × Fin 2,‖X p.1 p.2‖))^2:=pow_le_pow_left₀ (norm_nonneg _) he _
    _≤B^4*(4*(∑ a,∑ b,‖X a b‖^2)):=by rw [mul_pow,←pow_mul];exact mul_le_mul_of_nonneg_left hc' (by positivity)
    _=_:=by ring

def X (s : Proposal N d) (η : ℝ) := blk (selector (a s) (b s)) (resolvent (graphOf s) η) (selector (c s) (e s))
def L (s : Proposal N d) (η : ℝ) := 1-blk (selector (a s) (b s))
  (resolvent (graphOf s) η) (selector (a s) (b s))*Vu.DefectActualFourTerminalFactor.J
def R (s : Proposal N d) (η : ℝ) := 1+Vu.DefectActualFourTerminalFactor.J*blk (selector (c s) (e s))
  (deletedGreen η (deleted s)) (selector (c s) (e s))

theorem actual_mark_bound (s : Proposal N d) (η B : ℝ) (hη : 0<η) (hB : 0≤B)
    (hs : Admissible s) (hu : IsUnit (L s η)) (hL : ∀ i,‖(L s η)⁻¹ 0 i‖≤B)
    (hR : ∀ j,‖R s η j 1‖≤B) :
    ‖deletedGreen η (deleted s) (a s) (e s)‖^2≤4*B^4*(∑ i,∑ j,‖X s η i j‖^2) := by
  have h:=actual_cross_factor s hs η hη hu
  have hh:=congrArg (fun M:B2=>M 0 1) h
  change blk _ (deletedGreen η (deleted s)) _ 0 1=((L s η)⁻¹*X s η*R s η) 0 1 at hh
  rw [blk_entry] at hh
  norm_num [pos] at hh
  rw [hh]
  exact compressed_entry _ _ _ _ _ _ hB hL hR

theorem actual_full_ward (η B : ℝ) (hη : 0<η) (hB : 0≤B) (hd : 0<d)
    (q : Proposal N d→Prop) (p : RegularGraph N d→Prop)
    (hgeo : ∀ s,guard q s → p (graphOf s))
    (hcap : ∀ s,guard q s → IsUnit (L s η) ∧ (∀ i,‖(L s η)⁻¹ 0 i‖≤B) ∧ (∀ k,‖R s η k 1‖≤B)) :
    (𝔼 s : Proposal N d,if guard q s then ‖deletedGreen η (deleted s) (a s) (b s)‖^2 else 0)≤
      16*B^4*(𝔼 g : RegularGraph N d,if p g then (signal g η).im/((N:ℝ)*η) else 0) := by
  let V:=fun s : Proposal N d=>if p (graphOf s) then 4*B^4*(∑ i,∑ k,‖X s η i k‖^2) else 0
  have hv (s : Proposal N d) : 0≤V s:=by dsimp [V];split <;> positivity
  have hb:=actual_deleted_pair_ward η q V hv (fun s hs=>by
    rw [show V s=4*B^4*(∑ i,∑ k,‖X s η i k‖^2) by simp [V,hgeo s hs]]
    obtain ⟨hu,hl,hr⟩:=hcap s hs
    exact actual_mark_bound s η B hη hB hs.1 hu hl hr)
  refine hb.trans_eq ?_
  rw [proposal_real,Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro g _
  have hw (i k : Fin 2) : (𝔼 l : OrientedEdge g,𝔼 r : OrientedEdge g,
      ‖(X ((proposalEquiv N d).symm ⟨g,l,r⟩) η) i k‖^2)=(signal g η).im/((N:ℝ)*η) := by
    let tag:=fun n : Fin 2=>decide (n≠0)
    have wh:=actual_cross_ward g hd η hη (tag i) (tag k)
    simp only [X,blk_entry,Complex.sq_norm]
    change (𝔼 l : OrientedEdge g,𝔼 r : OrientedEdge g,Complex.normSq
      ((shifted g η)⁻¹ (pos l.1 l.2.val i) (pos r.1 r.2.val k)))=_
    have hpos (u v : Fin N) (n : Fin 2) : pos u v n=endpoint (tag n) u v:=by
      by_cases he : n=0 <;> simp [pos,tag,endpoint,he]
    simpa only [hpos] using wh
  by_cases hg : p g
  · change (𝔼 l : OrientedEdge g,𝔼 r : OrientedEdge g,
      (if p g then 4*B^4*(∑ i,∑ k,‖X ((proposalEquiv N d).symm ⟨g,l,r⟩) η i k‖^2) else 0)) = _
    simp only [if_pos hg,←Finset.mul_expect,Fin.sum_univ_two,Finset.expect_add_distrib,hw]
    ring
  · simp [V,graphOf,proposalEquiv,hg]
#print axioms actual_full_ward
end Vu.DefectActualDeletedWardGain
