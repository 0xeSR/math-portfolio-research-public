import scripts.DefectActualStarBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base
/-! The exact same integer radius used by the common local graph
failure bound gives a polynomial deterministic reference tail in η.
No separately chosen, incompatible local radii. -/
noncomputable section
open scoped Classical
open Vu.DefectActualLocalStarScale Vu.DefectActualStarBudget
namespace Vu.DefectActualVariableRadiusTail
def exponent (d:ℕ) (γ:ℝ):ℝ:=γ*Real.logb (base d:ℝ) ((d:ℝ)-1)
theorem exponent_pos (d:ℕ) (hd:3≤d) (γ:ℝ) (hγ:0<γ):0<exponent d γ:=by
  have hb:1<(base d:ℝ):=by exact_mod_cast (show 1<base d by have:=base_three d;omega)
  have hq:(1:ℝ)<(d:ℝ)-1:=by
    have a:(3:ℝ)≤d:=by exact_mod_cast hd
    linarith
  exact mul_pos hγ (Real.logb_pos hb hq)
theorem decay (d:ℕ) (hd:3≤d) (γ η:ℝ) (hγ:0≤γ) (hη:0<η) (h1:η≤1):
    (((d:ℝ)-1)^(radius d γ η))⁻¹≤((d:ℝ)-1)*(2*η)^(exponent d γ):=by
  let B:ℝ:=(base d:ℝ)
  let q:ℝ:=(d:ℝ)-1
  let k:=Real.logb B q
  let M:=⌊η⁻¹⌋₊
  let r:=radius d γ η
  have hb:1<B:=by dsimp only [B];exact_mod_cast (show 1<base d by have:=base_three d;omega)
  have hq:1<q:=by
    dsimp [q]
    have a:(3:ℝ)≤d:=by exact_mod_cast hd
    linarith
  have kb:0≤k:=(Real.logb_pos hb hq).le
  have hbq:B^k=q:=Real.rpow_logb (by linarith) hb.ne' (by linarith)
  have hm:1≤M:=(Nat.one_le_floor_iff _).mpr ((one_le_inv₀ hη).mpr h1)
  have hm':0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hp:=LocalLaw.logarithmicRadius_inverse_bound γ (base d+1) M (base_three d) hm
  have hh:(B^r)⁻¹≤B/(M:ℝ)^γ:=by simpa only [Nat.add_sub_cancel] using hp
  have pw (b:ℝ) (hb0:0≤b) (t:ℝ): (b^r)^t=(b^t)^r:=by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul hb0,←Real.rpow_mul hb0,mul_comm]
  have hs:((B^r)⁻¹)^k=(q^r)⁻¹:=by rw [Real.inv_rpow (by positivity),pw B (by linarith) k,hbq]
  have hw:=Real.rpow_le_rpow (by positivity : 0≤(B^r)⁻¹) hh kb
  rw [hs,Real.div_rpow (by linarith) (Real.rpow_nonneg hm'.le _),hbq,←Real.rpow_mul hm'.le] at hw
  have hf:η⁻¹<(M:ℝ)+1:=Nat.lt_floor_add_one _
  have hfm : (1:ℝ)≤M:=by exact_mod_cast hm
  have hp2:(M:ℝ)⁻¹≤2*η:=by
    apply (inv_le_iff_one_le_mul₀ hm').mpr
    have hh0:=mul_le_mul_of_nonneg_right (show η⁻¹≤(M:ℝ)*2 by linarith) hη.le
    rw [inv_mul_cancel₀ hη.ne'] at hh0
    linarith
  have hs2:=Real.rpow_le_rpow (inv_nonneg.mpr hm'.le) hp2 (mul_nonneg hγ kb)
  rw [Real.inv_rpow hm'.le] at hs2
  exact hw.trans (by simpa only [div_eq_mul_inv,exponent,B,q,k] using mul_le_mul_of_nonneg_left hs2 (by linarith : 0≤q))
#print axioms exponent_pos
#print axioms decay
end Vu.DefectActualVariableRadiusTail
