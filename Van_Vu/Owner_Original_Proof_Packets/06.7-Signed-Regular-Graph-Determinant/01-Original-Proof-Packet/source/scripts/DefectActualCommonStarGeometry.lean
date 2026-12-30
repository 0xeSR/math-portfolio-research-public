import scripts.DefectActualAnchorSeparation
import scripts.DefectActualLocalStarFailure
/-! Joint graph-and-mark failure rate for all root/remote-anchor
neighborhoods to be trees and mutually separated, on the actual same-N law. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarWitness Vu.DefectUniformGraphEndpoint
open Vu.DefectActualAnchorSeparation Vu.DefectActualLocalStarFailure
namespace Vu.DefectActualCommonStarGeometry
variable {N d j : ℕ}
def near (g : RegularGraph N d) (t : Coordinates g j) (R : ℕ) (i k : I d j) : Prop :=
  k≠i ∧ anchor g t k∈LocalLaw.graphBallVertices g.val (anchor g t i) R
def far (g : RegularGraph N d) (t : Coordinates g j) (R : ℕ) : Prop :=∀ i k,¬near g t R i k
theorem close_any (g : RegularGraph N d) (R j : ℕ) (hN : 0<N) (hd : 0<d) :
    (𝔼 t : Coordinates g j,if far g t R then (0:ℝ) else 1)≤
      ((j+j*d:ℕ):ℝ)^2*((d+1:ℕ):ℝ)^R/(N:ℝ) := by
  let A:=I d j
  let Y:=fun t : Coordinates g j=>fun i k : A=>if near g t R i k then (1:ℝ) else 0
  have hy (t : Coordinates g j) (i k : A) : 0≤Y t i k:=by dsimp [Y];split <;> norm_num
  have hw (t : Coordinates g j) : (if far g t R then (0:ℝ) else 1)≤∑ i : A,∑ k : A,Y t i k := by
    by_cases hh : far g t R
    · rw [if_pos hh];exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>hy t i k))
    · rw [if_neg hh]
      obtain ⟨i,k,hik⟩ : ∃ i k,near g t R i k:=by simpa only [far,not_forall,not_not] using hh
      have h1:=Finset.single_le_sum (f:=fun v : A=>Y t i v)
        (fun k _=>hy t i k) (Finset.mem_univ k)
      have h2:=Finset.single_le_sum (f:=fun z : A=>∑ k : A,Y t z k)
        (fun z _=>Finset.sum_nonneg (fun k _=>hy t z k)) (Finset.mem_univ i)
      exact (by simpa only [Y,if_pos hik] using h1.trans h2)
  have hrow (i k : A) : (𝔼 t : Coordinates g j,Y t i k)≤ ((d+1:ℕ):ℝ)^R/(N:ℝ) := by
    by_cases hk : k=i
    · have hz (t : Coordinates g j) : Y t i k=0:=by simp [Y,near,hk]
      simp only [hz,Finset.expect_const_zero];positivity
    · simpa only [Y,near,ne_eq,hk,not_false_eq_true,true_and] using actual_pair_near g R hN hd i k hk
  refine (Finset.expect_le_expect (fun t _=>hw t)).trans ?_
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun k _=>hrow i k))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,A,I,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
  ring
theorem common_failure {j : ℕ} (r R K : ℕ) (hd : 3≤d) (hN : 0<N)
    [Nonempty (RegularGraph N d)] (hK : 2*r+1≤K)
    (hbudget : 2*K*LocalLaw.RegularGraph.patternSwitchSlack d K≤N*d) :
    (𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
      if avoids g (LocalLaw.nonTreeCenters g.val r) t ∧ far g t R then (0:ℝ) else 1)≤
      ((j+d*j:ℕ):ℝ)*((2*(d+1)*(2*r+2)^2*(d-1)^(3*r+1):ℕ):ℝ)/(N:ℝ)+
      ((j+j*d:ℕ):ℝ)^2*((d+1:ℕ):ℝ)^R/(N:ℝ) := by
  let A:=fun (g : RegularGraph N d) (t : Coordinates g j)=>avoids g (LocalLaw.nonTreeCenters g.val r) t
  let B:=fun (g : RegularGraph N d) (t : Coordinates g j)=>far g t R
  have hb (g : RegularGraph N d) (t : Coordinates g j) :
      (if A g t ∧ B g t then (0:ℝ) else 1)≤(if A g t then 0 else 1)+(if B g t then 0 else 1) := by
    by_cases h : A g t <;> by_cases k : B g t <;> norm_num [h,k]
  refine (Finset.expect_le_expect (fun g _=>Finset.expect_le_expect (fun t _=>hb g t))).trans ?_
  simp only [Finset.expect_add_distrib]
  apply add_le_add (actual_local_failure r K j hd hK hN hbudget)
  exact (Finset.expect_le_expect (fun g _=>close_any g R j hN (by omega))).trans_eq (Fintype.expect_const _)
#print axioms close_any
#print axioms common_failure
end Vu.DefectActualCommonStarGeometry
