import scripts.DefectActualConditionalSwitchDrift
/-! All actual independent oriented-endpoint second moments, conjugated
and nonconjugated. With zero adjacency insertions the conjugated kernel
is Ward; with one or two insertions only bounded scalar terms remain.
Nonconjugated contributions involve the holomorphic trace-square signal. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
namespace Vu.DefectActualCovarianceTraces
open Vu.DefectActualWeightedCross Vu.DefectActualRegularSwitchLaw
  Vu.DefectUniformGraphEndpoint Vu.DefectActualEdgeResolventMoments
  Vu.DefectActualSimpleSwitchRatio Vu.DefectOrientedCovariance
  Vu.DefectActualConditionalSwitchDrift Vu.DefectActualSpectralLog
variable {N d : ℕ} (g : RegularGraph N d)
abbrev A:=g.val.adjMatrix ℂ
abbrev Z (η : ℝ) : ℂ := (η:ℂ)*Complex.I

theorem kernel_other : kernel g.val d false true=(d:ℂ)⁻¹ • A g := by
  ext i j
  by_cases h : g.val.Adj i j <;> simp [kernel,A,SimpleGraph.adjMatrix_apply,h]

theorem inv_both (η : ℝ) (hη : 0<η) :
    resolvent g η*(A g-Z η • (1:Matrix (Fin N) (Fin N) ℂ))=1 ∧
      (A g-Z η • (1:Matrix (Fin N) (Fin N) ℂ))*resolvent g η=1 :=
  ⟨Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero g η hη)),
   Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (shifted_det_nonzero g η hη))⟩

theorem commutes (η : ℝ) (hη : 0<η) : resolvent g η*A g=A g*resolvent g η :=
  (Vu.DefectWardResolvent.right_action _ _ _ (inv_both g η hη).1).trans
  (Vu.DefectWardResolvent.left_action _ _ _ (inv_both g η hη).2).symm

def choose3 (i i' j j' : Bool) (x y z : ℂ) : ℂ :=
  if i=i' then (if j=j' then x else y) else (if j=j' then y else z)

set_option maxHeartbeats 1000000 in
theorem covariance_cases (hd : 0<d) (η : ℝ) (hη : 0<η)
    (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.transpose=T) (i i' j j' : Bool) :
    (𝔼 p : Edge g,𝔼 q : Edge g,
      resolvent g η (site g i p) (site g j q)*T (site g i' p) (site g j' q))=
      choose3 i i' j j' ((resolvent g η*T).trace)
        ((d:ℂ)⁻¹*(A g*(resolvent g η*T)).trace)
        (((d:ℂ)⁻¹)^2*(A g*(A g*(resolvent g η*T))).trace)/(N:ℂ)^2 := by
  rw [iid_cross_product_trace g hd _ T hT]
  have hR : (resolvent g η*A g)*T=A g*(resolvent g η*T) := by rw [commutes g η hη,Matrix.mul_assoc]
  have hRR : ((A g*resolvent g η)*A g)*T=A g*(A g*(resolvent g η*T)) := by
    rw [Matrix.mul_assoc (A g),Matrix.mul_assoc (A g),hR]
  cases i <;> cases i' <;> cases j <;> cases j' <;>
    simp only [choose3, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
      kernel_self,kernel_reverse,kernel_other,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul, smul_eq_mul,
      hR,hRR,Matrix.mul_assoc] <;> ring

theorem starZ (η : ℝ) : star (Z η)= -Z η := by
  simp [Z,Complex.star_def]

theorem squared_ward (η : ℝ) (hη : 0<η) :
    (resolvent g η*(resolvent g η)ᴴ).trace =
      (((resolvent g η).trace.im/η:ℝ):ℂ) := by
  let K:=resolvent g η
  have hz : (Z η).im=η := by simp [Z,Complex.mul_im]
  have hW:=Vu.DefectWardResolvent.ward_selfadjoint (A g) K (Z η) (hz.symm ▸ hη)
    (shifted_adjacency_hermitian g) (inv_both g η hη).1
  rw [hz] at hW
  have hstar := Matrix.trace_conjTranspose (K*Kᴴ)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hstar
  have hi:=congrArg Complex.im hstar
  simp only [Complex.star_def,Complex.conj_im] at hi
  apply Complex.ext
  · exact hW
  · change (K*Kᴴ).trace.im=0
    linarith

theorem starred_symmetric (η : ℝ) : (resolvent g η)ᴴ.transpose=(resolvent g η)ᴴ := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply]
  exact congrArg star (shifted_inverse_symmetric g η i j)

theorem one_conjugate (η : ℝ) (hη : 0<η) :
    (A g*(resolvent g η*(resolvent g η)ᴴ)).trace=(((resolvent g η).trace.re:ℝ):ℂ) := by
  let K:=resolvent g η
  have hstar:=Vu.DefectWardResolvent.conjugate_inverse (A g) K (Z η)
    (shifted_adjacency_hermitian g) (inv_both g η hη).1
  rw [starZ] at hstar
  have h:=congrArg Matrix.trace (Vu.DefectWardResolvent.conjugated_first (A g) K Kᴴ
    (Z η) (inv_both g η hη).1 (inv_both g η hη).2 hstar)
  simp only [Matrix.trace_smul,smul_eq_mul,Matrix.trace_add,Matrix.trace_conjTranspose] at h
  apply Complex.ext
  · have hr:=congrArg Complex.re h
    simp [Complex.mul_re,Complex.star_def] at hr
    change (A g*(K*Kᴴ)).trace.re=K.trace.re
    linarith
  · have hi:=congrArg Complex.im h
    simp [Complex.mul_im,Complex.star_def] at hi
    change (A g*(K*Kᴴ)).trace.im=0
    linarith

theorem two_conjugate (η : ℝ) (hη : 0<η) :
    (A g*(A g*(resolvent g η*(resolvent g η)ᴴ))).trace=
      (N:ℂ)-(η:ℂ)*(((resolvent g η).trace.im:ℝ):ℂ) := by
  let K:=resolvent g η
  have hstar:=Vu.DefectWardResolvent.conjugate_inverse (A g) K (Z η)
    (shifted_adjacency_hermitian g) (inv_both g η hη).1
  rw [starZ] at hstar
  have hh:=congrArg Matrix.trace (Vu.DefectWardResolvent.conjugated_second (A g) K Kᴴ
    (Z η) (inv_both g η hη).1 (inv_both g η hη).2 hstar)
  simp only [Matrix.trace_smul,smul_eq_mul,Matrix.trace_add,Matrix.trace_one,Fintype.card_fin] at hh
  rw [show (K*Kᴴ).trace=((K.trace.im/η:ℝ):ℂ) from squared_ward g η hη] at hh
  rw [hh, Complex.ofReal_div]
  have hη' : (η:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hη.ne'
  unfold Z
  dsimp only [K]
  field_simp [hη']; ring_nf; simp; ring

theorem conjugated_covariance (hd : 0<d) (η : ℝ) (hη : 0<η) (i i' j j' : Bool) :
    (𝔼 p : Edge g,𝔼 q : Edge g,
      C g η i j p q*star (C g η i' j' p q))=
      choose3 i i' j j' (((resolvent g η).trace.im/η:ℝ):ℂ)
        ((d:ℂ)⁻¹*(((resolvent g η).trace.re:ℝ):ℂ))
        (((d:ℂ)⁻¹)^2*((N:ℂ)-(η:ℂ)*(((resolvent g η).trace.im:ℝ):ℂ)))/(N:ℂ)^2 := by
  have hh:=covariance_cases g hd η hη _ (starred_symmetric g η) i i' j j'
  rw [squared_ward g η hη,one_conjugate g η hη,two_conjugate g η hη] at hh
  convert hh using 1
  apply Finset.expect_congr rfl
  intro p _
  apply Finset.expect_congr rfl
  intro q _
  change _ = _*star (resolvent g η (site g j' q) (site g i' p))
  exact congrArg (fun x:ℂ => C g η i j p q*star x)
    (shifted_inverse_symmetric g η (site g i' p) (site g j' q))

theorem holomorphic_covariance (hd : 0<d) (η : ℝ) (hη : 0<η) (i i' j j' : Bool) :
    (𝔼 p : Edge g,𝔼 q : Edge g,C g η i j p q*C g η i' j' p q)=
      choose3 i i' j j' ((resolvent g η*resolvent g η).trace)
        ((d:ℂ)⁻¹*((resolvent g η).trace+(Z η)*(resolvent g η*resolvent g η).trace))
        (((d:ℂ)⁻¹)^2*((N:ℂ)+2*(Z η)*(resolvent g η).trace+
          (Z η)^2*(resolvent g η*resolvent g η).trace))/(N:ℂ)^2 := by
  have hsym : (resolvent g η).transpose=resolvent g η := by
    ext a b; exact shifted_inverse_symmetric g η b a
  have hh:=covariance_cases g hd η hη _ hsym i i' j j'
  rw [Vu.DefectWardResolvent.nonconjugated_first_trace _ _ _ (inv_both g η hη).2,
    Vu.DefectWardResolvent.nonconjugated_second_trace _ _ _ (inv_both g η hη).2] at hh
  simpa [Fintype.card_fin,pow_two] using hh

#print axioms covariance_cases
#print axioms conjugated_covariance
#print axioms holomorphic_covariance
end Vu.DefectActualCovarianceTraces
