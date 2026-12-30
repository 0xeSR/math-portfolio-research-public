import scripts.DefectActualTreeCavityNormalization
/-! Concrete pure-imaginary determinant height: turn the source model
into the actual unscaled adjacency resolvent, then delete every remote
edge. No pre-existing old/deleted-entry or inverse hypothesis is used. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectKestenMcKayCavityGlue
  Vu.DefectActualMarkedTreeReference Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
namespace Vu.DefectActualOldMarkedCavity
variable {n d N : ℕ}
theorem center_law (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0<η):
    g d η*(1+center d η*g d η)=center d η:=by
  have hd' : (3:ℝ)≤d:=by exact_mod_cast hd
  have hu:=Vu.DefectTransportCoefficient.cavityU_pos d η hd hη.le
  have hi : (-(η:ℂ)*Complex.I-(d:ℂ)*g d η)≠0:=by
    intro hx
    have hh:=congrArg Complex.im hx
    simp [g,Complex.mul_im] at hh
    nlinarith [mul_pos (show 0<(d:ℝ) by linarith) hu]
  have hg:=g_ne_zero d η hd hη
  have hp:=spectral_point d η hd hη
  push_cast at hp
  have hz : (-(η:ℂ)*Complex.I-(d:ℂ)*g d η)=(g d η)⁻¹-g d η:=by
    rw [neg_mul,←hp];ring
  let q:=(-(η:ℂ)*Complex.I-(d:ℂ)*g d η)
  change g d η*(1+q⁻¹*g d η)=q⁻¹
  apply mul_right_cancel₀ hi
  calc
    _=g d η*q+(q⁻¹*q)*(g d η)^2:=by dsimp only [q];ring
    _=1:=by rw [inv_mul_cancel₀ hi,show q=(g d η)⁻¹-g d η from hz,mul_sub,mul_inv_cancel₀ hg];ring
    _=q⁻¹*q:=(inv_mul_cancel₀ hi).symm
theorem cavity_norm (d : ℕ) (η : ℝ) (hd : 3≤d) (hη : 0<η):‖g d η‖≤1:=by
  have hx:=semicircleRoot_norm_le_one (param d η)
  rw [normalized_semicircle d η hd hη,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos d hd)] at hx
  have hd' : (3:ℝ)≤d:=by exact_mod_cast hd
  have hs:=Real.sq_sqrt (show 0≤(d:ℝ)-1 by linarith)
  have hf : 1≤factor d:=by
    unfold factor;nlinarith [Real.sqrt_nonneg ((d:ℝ)-1)]
  have hl : ‖g d η‖≤factor d*‖g d η‖:=by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg (g d η))
  exact hl.trans hx

theorem actual_old (G : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd : 3≤d) (η : ℝ) (hη : 0<η)
    (f:I n→Fin N) (r l R : ℕ) (hr : r≤l) (hR : 4*l+1≤R) (hg : ∀o,graphBallExcess G.val o R≤1)
    (ht : ∀i,(graphBall G.val (f i) (r+1)).IsTree) (ha : ∀i,G.val.Adj (f i) (f (swap i)))
    (hf : ∀i j, i≠j → swap i≠j → ((4*r+1:ℕ):ℕ∞)<G.val.edist (f i) (f j))
    (ε : ℝ) (he : ∀i j,let G' : LocalLaw.RegularGraph N d:=G
      ‖G'.G (param d η) (f i) (f j)-G'.P l (param d η) (semicircleRoot (param d η)) (f i) (f j)‖≤ε)
    (i j:I n) :
    ‖raw G ((η:ℂ)*Complex.I) (f i) (f j)-K₀ (center d η) (g d η) i j‖≤gap d (param d η) r ε/factor d:=by
  let G' : LocalLaw.RegularGraph N d:=G
  have hz : 0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have hh:=actual_marked G' hd (param d η) hz f r l R hr hR hg ht ha hf ε he i j
  have hrw : G'.G (param d η)=(factor d:ℂ) • raw G ((η:ℂ)*Complex.I):=
    source_raw G _ hd (by simpa [Complex.mul_im] using hη)
  have hs : K₀ ((factor d:ℂ)*center d η) (g d η)=(factor d:ℂ) • (K₀ (center d η) (g d η):_root_.Matrix (I n) (I n) ℂ):=by
    unfold K₀;rw [smul_sub,smul_smul,smul_smul,mul_assoc]
  rw [hrw,normalized_edge d η hd hη,normalized_center d η hd hη,hs,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos d hd)] at hh
  exact (le_div_iff₀ (factor_pos d hd)).mpr (by simpa [mul_comm] using hh)
#print axioms center_law
#print axioms cavity_norm
#print axioms actual_old
end Vu.DefectActualOldMarkedCavity
