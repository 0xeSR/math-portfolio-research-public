import scripts.DefectActualUniformStarBudget
/-! Explicit uniform deterministic coefficients for the near-tree
star comparison. At fixed d,j,n,H the constants are independent of N,
η, the sampled graph, and the root order. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualTreeCavityNormalization Vu.DefectActualUniformStarScales Vu.DefectActualUniformStarBudget Vu.DefectActualScalarStarMean
  Vu.DefectActualFirstRootAverage Vu.DefectKestenMcKayCavityGlue Vu.DefectActualOldMarkedCavity
namespace Vu.DefectActualTreeUniformRate
def weight (d j:ℕ) (H:ℝ):ℝ:=((j:ℝ)^2)^2*(2*(j:ℝ)*(H+(d:ℝ)))^2
def cL (d j:ℕ) (H:ℝ):ℝ:=Lmul j (H+d)
def cK (d j n:ℕ) (H:ℝ):ℝ:=Kmul n*cL d j H
def cR (d j:ℕ) (H:ℝ):ℝ:=4*weight d j H
def cM (d j:ℕ) (H:ℝ):ℝ:=(2*663552)*weight d j H
theorem tree_budget (N d j n:ℕ) (η H δ B B₀ U V b:ℝ) (hd:3≤d) (hη:0<η) (hh:η≤H)
    (hδ:0≤δ) (hδ1:δ≤1) (hB:0≤B) (hb0:B≤B₀) (hU:0≤U) (hb:0≤b) (hV:0≤V)
    (hx:normalized N η≤1) (hL:0≤loss_j j (center d η) δ) (hl:loss_j j (center d η) δ≤1)
    (hK:0≤kappa n (loss_j j (center d η) δ)) (hu:U≤V*(normalized N η+b)):
    let m:=center d η
    let L:=loss_j j m δ
    let K:=kappa n L
    budget N n j m (g d η) δ η L K B U≤
      finalC n (cL d j H) (cK d j n H) B₀ (cR d j H) (cM d j H) V*δ^2*(normalized N η+b)+
        64*(cR d j H)*(normalized N η)^2:=by
  intro m L K
  have hH:0≤H:=hη.le.trans hh
  have hm:‖m‖≤1:=Vu.DefectActualHYMarkedDeletion.center_norm d η hd hη
  have ht:=tree_inv d η H hd hη hh
  have hw:rootWeight j m≤weight d j H:=by unfold rootWeight weight;gcongr
  have posW:0≤weight d j H:=by unfold weight;positivity
  have hroot:L≤cL d j H*δ:=root_uniform d j η H δ hd hη hh hδ
  have hk0:0≤Kmul n:=by unfold Kmul;positivity
  have hL0:0≤cL d j H:=by unfold cL Lmul;positivity
  have hK0:0≤cK d j n H:=mul_nonneg hk0 hL0
  have hin:K≤cK d j n H*δ:=(insertion n L hL hl).trans ((mul_le_mul_of_nonneg_left hroot hk0).trans_eq (by unfold cK;ring))
  have hrat:0≤normalized N η:=by unfold normalized;positivity
  have hρ:rho N j m δ η≤cR d j H*(normalized N η)^2:=by
    rw [rho_exact];apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₂:‖m‖+δ≤2:=by linarith
    exact (mul_le_mul hw (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _) posW).trans_eq (by unfold cR;ring)
  have hmate:mateErr N j m δ η≤cM d j H*normalized N η:=by
    rw [mate_exact];apply mul_le_mul_of_nonneg_right _ hrat
    have h₂:‖m‖+δ≤2:=by linarith
    have hδ₂:δ^2≤1:=by nlinarith [mul_self_le_mul_self hδ hδ1]
    unfold cM
    calc
      _≤663552*weight d j H*2*1:=by gcongr
      _=_:=by ring
  exact bounded N n j m (g d η) δ η L K B U (cL d j H) (cK d j n H) B₀ (cR d j H) (cM d j H) V b
    hδ hη.le hL hK hB hU hb hL0 hK0 (hB.trans hb0) (mul_nonneg (by norm_num) posW)
    (mul_nonneg (by norm_num) posW) hV hx hroot hin hb0 (by linarith [cavity_norm d η hd hη]) hρ hmate hu
#print axioms tree_budget
end Vu.DefectActualTreeUniformRate
