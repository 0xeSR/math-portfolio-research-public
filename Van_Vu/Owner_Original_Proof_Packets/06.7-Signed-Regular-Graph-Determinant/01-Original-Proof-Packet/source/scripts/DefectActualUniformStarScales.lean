import scripts.DefectActualFirstRootAverage
/-! Deterministic scaling of the graph comparison budget. The root Schur
loss is exactly linear in the original source error; the insertion loss
is linear plus quadratic with controlled constants, and neither depends
on N through the number of roots. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualPairedEntryCap Vu.DefectActualFirstRootAverage Vu.DefectActualScalarStarMean
  Vu.DefectActualTreeCavityNormalization Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualUniformStarScales
def Lmul (j:ℕ) (M:ℝ):ℝ:=1+(j:ℝ)^2*(4*(M+2*(j:ℝ)*M)+4*((j:ℝ)*M*(2*(j:ℝ)*M)))
def Kmul (n:ℕ):ℝ:=let c:ℝ:=Fintype.card (I n);10*c+2+c*(1+2*c)
theorem root_exact (j:ℕ) (m:ℂ) (δ:ℝ):loss_j j m δ=Lmul j ‖m⁻¹‖*δ:=by
  simp only [loss_j,Lmul,Vu.DefectActualRootSchurComparison.loss,Vu.DefectActualRootSchurComparison.cap,Vu.DefectActualRootSchurLipschitz.budget,Fintype.card_fin];ring
theorem tree_inv (d:ℕ) (η H:ℝ) (hd:3≤d) (hη:0<η) (hH:η≤H):‖(center d η)⁻¹‖≤H+(d:ℝ):=by
  unfold center
  rw [inv_inv]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
  have hn:‖(d:ℂ)‖=((d:ℝ)):=by simp
  rw [hn];exact add_le_add hH ((mul_le_mul_of_nonneg_left (cavity_norm d η hd hη) (Nat.cast_nonneg d)).trans_eq (mul_one _))
theorem root_uniform (d j:ℕ) (η H δ:ℝ) (hd:3≤d) (hη:0<η) (hH:η≤H) (hδ:0≤δ):
    loss_j j (center d η) δ≤Lmul j (H+(d:ℝ))*δ:=by
  rw [root_exact];apply mul_le_mul_of_nonneg_right _ hδ
  unfold Lmul
  have h:=tree_inv d η H hd hη hH
  have hH0:0≤H+(d:ℝ):=(norm_nonneg _).trans h
  gcongr
theorem insertion (n:ℕ) (L:ℝ) (hL:0≤L) (h1:L≤1):kappa n L≤Kmul n*L:=by
  let c:ℝ:=Fintype.card (I n)
  have hsq:L^2≤L:=by nlinarith [mul_nonneg hL (sub_nonneg.mpr h1)]
  have hh:=mul_le_mul_of_nonneg_left hsq (by positivity : 0≤c*(1+2*c))
  unfold kappa Kmul Vu.DefectActualInsertionBlock.cap
  change _≤(10*c+2+c*(1+2*c))*L
  change 8*c*L+(1+2*c)*L+L+c*(1+2*c)*L^2≤_
  linarith only [hh]
def normalized (N:ℕ) (η:ℝ):ℝ:=((N:ℝ)*η)⁻¹
def rootWeight (j:ℕ) (m:ℂ):ℝ:=((j:ℝ)^2)^2*(2*(j:ℝ)*‖m⁻¹‖)^2
theorem rho_exact (N j:ℕ) (m:ℂ) (δ η:ℝ):
    rho N j m δ η=rootWeight j m*(‖m‖+δ)^2*(normalized N η)^2:=by
  unfold rho rootWeight normalized;ring_nf
theorem mate_exact (N j:ℕ) (m:ℂ) (δ η:ℝ):
    mateErr N j m δ η=663552*rootWeight j m*(‖m‖+δ)*δ^2*normalized N η:=by
  unfold mateErr rootWeight normalized;ring_nf
#print axioms tree_inv
#print axioms root_uniform
#print axioms insertion
#print axioms rho_exact
#print axioms mate_exact
end Vu.DefectActualUniformStarScales
