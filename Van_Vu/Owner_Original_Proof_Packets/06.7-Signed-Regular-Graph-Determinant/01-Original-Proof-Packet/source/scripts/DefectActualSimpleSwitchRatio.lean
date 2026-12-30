import scripts.DefectSimpleSwitchBase
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualSimpleSwitchRatio
open Vu.DefectUniformGraphEndpoint Vu.DefectActualRegularSwitchLaw
  Vu.DefectActualSpectralLog Vu.DefectDeterminantRatio

theorem basis_single {V : Type*} (x : V) : basis x=Pi.single x 1 := by
  funext i
  by_cases h : i=x
  · subst i; simp [basis]
  · simp only [basis,if_neg h,Pi.single_eq_of_ne h]

/-- Exact four-entry compression, valid regardless of endpoint coincidence. -/
theorem bilinear_four {V : Type*} [Fintype V] (K : Matrix V V ℂ) (a b c e : V) :
    dotProduct (difference a b) (K *ᵥ difference c e)=
      (K a c-K a e)-(K b c-K b e) := by
  simp [difference,basis_single,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,
    single_one_dotProduct,Matrix.mulVec_single_one]
  ring

theorem bilinear_bound {V : Type*} [Fintype V] (K : Matrix V V ℂ)
    (a b c e : V) (R : ℝ) (hK : ∀ i j, ‖K i j‖≤R) :
    ‖dotProduct (difference a b) (K *ᵥ difference c e)‖≤4*R := by
  rw [bilinear_four]
  calc
    _ ≤ ‖K a c-K a e‖+‖K b c-K b e‖ := norm_sub_le _ _
    _ ≤ (R+R)+(R+R) := add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hK _ _) (hK _ _)))
      ((norm_sub_le _ _).trans (add_le_add (hK _ _) (hK _ _)))
    _ = _ := by ring

theorem compression_entry_bound {V : Type*} [Fintype V] (K : Matrix V V ℂ)
    (a b c e : V) (R : ℝ) (hK : ∀ i j, ‖K i j‖≤R) (i j : Fin 2) :
    ‖(updateV a b c e*K*updateU a b c e) i j‖≤4*R := by
  rw [Matrix.mul_assoc]
  change ‖dotProduct (updateV a b c e i) (K *ᵥ (fun k=>updateU a b c e k j))‖≤_
  fin_cases i <;> fin_cases j
  · simpa [updateU,updateV] using bilinear_bound K e b a c R hK
  · simpa [updateU,updateV] using bilinear_bound K e b e b R hK
  · simpa [updateU,updateV] using bilinear_bound K a c a c R hK
  · simpa [updateU,updateV] using bilinear_bound K a c e b R hK

theorem actual_compression_norm_bound {N d : ℕ} (s : Proposal N d) (g : RegularGraph N d)
    (η : ℝ) (hη : 0<η) (i j : Fin 2) :
    ‖(simpleV s*(shifted g η)⁻¹*simpleU s) i j‖≤4/η := by
  have hK (a b : Fin N) : ‖((shifted g η)⁻¹) a b‖≤1/η :=
    shifted_inverse_entry_bound _ (shifted_adjacency_hermitian g) η hη a b
  simpa [simpleU,simpleV,mul_div_assoc] using
    compression_entry_bound (shifted g η)⁻¹ (a s) (b s) (c s) (e s) (1/η) hK i j

theorem actual_switch_log_cap {N d : ℕ} (s : Proposal N d) (h : Admissible s)
    (η : ℝ) (hη : 0<η) :
    |smoothedLogDet (switchedGraph s h) η-smoothedLogDet (graphOf s) η|≤
      Real.log (2*(1+4/η)^2) := by
  have hunit (i j : Fin 2) : ‖(1:Matrix (Fin 2) (Fin 2) ℂ) i j‖≤1 := by
    by_cases hh : i=j <;> simp [Matrix.one_apply,hh]
  have hf (i j : Fin 2) : ‖forwardCompression s η i j‖≤1+4/η := by
    unfold forwardCompression
    rw [Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hunit i j) (actual_compression_norm_bound s (graphOf s) η hη i j))
  have hr (i j : Fin 2) : ‖reverseCompression s h η i j‖≤1+4/η := by
    unfold reverseCompression
    rw [Matrix.add_apply,Matrix.neg_mul,Matrix.neg_mul,Matrix.neg_apply]
    exact (norm_add_le _ _).trans (add_le_add (hunit i j)
      (by rw [norm_neg];exact actual_compression_norm_bound s (switchedGraph s h) η hη i j))
  rw [actual_switch_log_increment s h η hη]
  exact rank_two_log_bound _ _ _ (by positivity) (actual_switch_ratio_reversal s h η hη) hf hr

/-- Nonconjugate transpose symmetry of the shifted real adjacency inverse. -/
theorem shifted_inverse_symmetric {N d : ℕ} (g : RegularGraph N d) (η : ℝ) :
    ∀ i j, ((shifted g η)⁻¹) i j=((shifted g η)⁻¹) j i := by
  have H : (shifted g η).transpose=shifted g η := by
    ext i j
    simp only [shifted,Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply]
    simp [SimpleGraph.adjMatrix_apply, g.val.adj_comm, Matrix.one_apply,eq_comm]
  have H' : ((shifted g η)⁻¹).transpose=(shifted g η)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,H]
  intro i j
  exact (congrArg (fun A : Matrix (Fin N) (Fin N) ℂ=>A i j) H').symm

/-- Exact manuscript polynomial det(I+V G U), with G the actual shifted
adjacency inverse, and old orientation (a,b),(c,e). -/
theorem actual_switch_det_polynomial {N d : ℕ} (s : Proposal N d) (η : ℝ) :
    let K := (shifted (graphOf s) η)⁻¹
    (forwardCompression s η).det=
      (1-K (a s) (b s)-K (c s) (e s)+K (a s) (e s)+K (b s) (c s))^2-
      (K (a s) (a s)+K (c s) (c s)-2*K (a s) (c s))*
      (K (b s) (b s)+K (e s) (e s)-2*K (b s) (e s)) := by
  dsimp only
  let K := (shifted (graphOf s) η)⁻¹
  have hsym := shifted_inverse_symmetric (graphOf s) η
  have hcomp (i j : Fin 2) : (simpleV s*K*simpleU s) i j=
      dotProduct (simpleV s i) (K *ᵥ (fun k=>simpleU s k j)) := by
    rw [Matrix.mul_assoc]
    rfl
  have h00 : (simpleV s*K*simpleU s) 0 0 =
      (K (e s) (a s)-K (e s) (c s))-(K (b s) (a s)-K (b s) (c s)) := by
    rw [hcomp]
    exact bilinear_four K (e s) (b s) (a s) (c s)
  have h01 : (simpleV s*K*simpleU s) 0 1 =
      (K (e s) (e s)-K (e s) (b s))-(K (b s) (e s)-K (b s) (b s)) := by
    rw [hcomp]
    exact bilinear_four K (e s) (b s) (e s) (b s)
  have h10 : (simpleV s*K*simpleU s) 1 0 =
      (K (a s) (a s)-K (a s) (c s))-(K (c s) (a s)-K (c s) (c s)) := by
    rw [hcomp]
    exact bilinear_four K (a s) (c s) (a s) (c s)
  have h11 : (simpleV s*K*simpleU s) 1 1 =
      (K (a s) (e s)-K (a s) (b s))-(K (c s) (e s)-K (c s) (b s)) := by
    rw [hcomp]
    exact bilinear_four K (a s) (c s) (e s) (b s)
  change (1+simpleV s*K*simpleU s).det =
    (1-K (a s) (b s)-K (c s) (e s)+K (a s) (e s)+K (b s) (c s))^2-
    (K (a s) (a s)+K (c s) (c s)-2*K (a s) (c s))*
    (K (b s) (b s)+K (e s) (e s)-2*K (b s) (e s))
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply,Matrix.one_apply,Fin.zero_ne_one,(by decide : (1:Fin 2)≠0),
    if_true,if_false,h00,h01,h10,h11]
  have hS (i j : Fin N) : K i j=K j i := hsym i j
  rw [hS (e s) (a s),hS (e s) (c s),hS (b s) (a s),
    hS (e s) (b s),hS (c s) (a s),hS (c s) (b s)]
  ring

/-- Literal graph determinant ratio for an arbitrary marked switch
permutation. A rejection that leaves the graph fixed has ratio exactly 1;
no conditioning on acceptance enters the inverse relation. -/
def graphRatio {Ω : Type*} {N d : ℕ} (τ : Ω≃Ω) (g : Ω→RegularGraph N d)
    (η : ℝ) (s : Ω) : ℂ :=
  (shifted (g (τ s)) η).det/(shifted (g s) η).det

theorem graphRatio_nonzero {Ω : Type*} {N d : ℕ} (τ : Ω≃Ω)
    (g : Ω→RegularGraph N d) (η : ℝ) (hη : 0<η) (s : Ω) : graphRatio τ g η s≠0 :=
  div_ne_zero (shifted_det_nonzero _ _ hη) (shifted_det_nonzero _ _ hη)

theorem graphRatio_reverse {Ω : Type*} {N d : ℕ} (τ : Ω≃Ω)
    (hτ : Function.Involutive τ) (g : Ω→RegularGraph N d) (η : ℝ) (s : Ω) :
    graphRatio τ g η (τ s)=(graphRatio τ g η s)⁻¹ := by
  unfold graphRatio
  rw [hτ s,inv_div]

theorem graphRatio_reject {Ω : Type*} {N d : ℕ} (τ : Ω≃Ω)
    (g : Ω→RegularGraph N d) (η : ℝ) (hη : 0<η) (s : Ω) (hs : g (τ s)=g s) :
    graphRatio τ g η s=1 := by
  unfold graphRatio
  rw [hs,div_self (shifted_det_nonzero _ _ hη)]

theorem graphRatio_log_increment {Ω : Type*} {N d : ℕ} (τ : Ω≃Ω)
    (g : Ω→RegularGraph N d) (η : ℝ) (hη : 0<η) (s : Ω) :
    smoothedLogDet (g (τ s)) η-smoothedLogDet (g s) η=
      Real.log ‖graphRatio τ g η s‖ := by
  unfold graphRatio
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (shifted_det_nonzero _ _ hη))
    (norm_ne_zero_iff.mpr (shifted_det_nonzero _ _ hη))]
  rfl

/-- Acceptance and rejection cases on the exact *full* proposal space.
The rank-two log bound therefore applies before any conditioning on a
valid switch. -/
theorem full_proposal_switch_log_cap {N d : ℕ} (s : Proposal N d)
    (q : Proposal N d→Prop) (η : ℝ) (hη : 0<η) :
    |smoothedLogDet (graphOf (switchEquiv N d q s)) η-
        smoothedLogDet (graphOf s) η|≤Real.log (2*(1+4/η)^2) := by
  change |smoothedLogDet (graphOf (restrictedFlip rawFlip q s)) η-
      smoothedLogDet (graphOf s) η|≤_
  unfold restrictedFlip
  split
  · by_cases h : Admissible s
    · have hs : rawFlip s=switchedProposal s h := by unfold rawFlip;rw [dif_pos h]
      rw [hs]
      exact actual_switch_log_cap s h η hη
    · simp only [rawFlip,dif_neg h,sub_self,abs_zero]
      apply Real.log_nonneg
      have hh : 1≤1+4/η := by linarith [show 0≤4/η by positivity]
      nlinarith [sq_nonneg (1+4/η-1)]
  · simp only [sub_self,abs_zero]
    apply Real.log_nonneg
    have hh : 1≤1+4/η := by linarith [show 0≤4/η by positivity]
    nlinarith [sq_nonneg (1+4/η-1)]

/-- When a proposal is genuinely accepted, its literal adjacency
 determinant ratio equals the exact rank-two compression polynomial. -/
theorem graphRatio_accepted_compression {N d : ℕ} (s : Proposal N d)
    (q : Proposal N d→Prop) (η : ℝ) (hη : 0<η)
    (h : Admissible s) (hq : q s ∧ q (rawFlip s)) :
    graphRatio (switchEquiv N d q) graphOf η s=(forwardCompression s η).det := by
  have hs : rawFlip s=switchedProposal s h := by unfold rawFlip;rw [dif_pos h]
  unfold graphRatio
  change (shifted (graphOf (restrictedFlip rawFlip q s)) η).det/
       (shifted (graphOf s) η).det=_
  rw [restrictedFlip,if_pos hq,hs]
  change (shifted (switchedGraph s h) η).det/(shifted (graphOf s) η).det=_
  rw [actual_shift_switch s h η]
  exact det_ratio (shifted (graphOf s) η) (shifted (graphOf s) η)⁻¹ (simpleU s) (simpleV s)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero _ _ hη)))
    (shifted_det_nonzero _ _ hη)

/-- Exact unconditional marked simple-graph anti-inversion identity for
microscopic scalar caps and logdet smoothing, including rejections. -/
theorem actual_simple_anti_inversion (N d : ℕ) (q : Proposal N d→Prop)
    (η : ℝ) (w F : Proposal N d→ℂ)
    (hw : ∀ s, w (switchEquiv N d q s)=w s) :
    2*(∑ s, w s*F s*Vu.DefectMicroscopicTransfer.antiTest
        (graphRatio (switchEquiv N d q) graphOf η s))=
      ∑ s,w s*(F s-F (switchEquiv N d q s))*Vu.DefectMicroscopicTransfer.antiTest
        (graphRatio (switchEquiv N d q) graphOf η s) := by
  apply Vu.DefectMicroscopicTransfer.finite_exchangeability _ _ _ _ hw
  intro s
  apply graphRatio_reverse
  exact restrictedFlip_involutive rawFlip (rawFlip_involutive N d) q

#print axioms simpleSwitch_adjMatrix
#print axioms actual_shift_switch
#print axioms actual_switch_rank_le_two
#print axioms actual_switch_log_increment
#print axioms actual_switch_ratio_reversal
#print axioms actual_switch_log_cap
#print axioms actual_switch_det_polynomial
#print axioms graphRatio_reverse
#print axioms graphRatio_log_increment
#print axioms actual_simple_anti_inversion
#print axioms full_proposal_switch_log_cap
#print axioms graphRatio_accepted_compression

end Vu.DefectActualSimpleSwitchRatio
