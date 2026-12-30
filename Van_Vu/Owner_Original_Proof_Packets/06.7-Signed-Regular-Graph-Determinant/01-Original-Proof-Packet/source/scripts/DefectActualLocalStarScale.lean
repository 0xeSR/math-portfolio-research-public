import scripts.DefectActualLocalStarFailure
import Vu.DefectErrorLedger
/-! Source-matched mesoscopic local tree failure. The actual finite graph
and marked-star probability is bounded by C_d,j eta^(-gamma)/N using a
literal integer radius, without assuming distributional pointwise estimates. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarWitness Vu.DefectUniformGraphEndpoint
open Vu.DefectActualLocalStarFailure
namespace Vu.DefectActualLocalStarScale
def base (d : ℕ):ℕ:=4*(d+1)^3
def radius (d : ℕ) (γ η : ℝ):ℕ:=LocalLaw.logarithmicRadius γ (base d+1) (Nat.floor η⁻¹)

theorem poly (r : ℕ) : r+1≤2^r := by
  induction r with
  | zero=>simp
  | succ r hr=>rw [pow_succ];omega

theorem exponential (d r : ℕ) :
    2*(d+1)*(2*r+2)^2*(d-1)^(3*r+1)≤8*(d+1)*(d-1)*(base d)^r := by
  have hfirst : (2*r+2)^2≤4*4^r := by
    have hh:=Nat.pow_le_pow_left (poly r) 2
    have h4 : (2^r)^2=4^r := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    rw [h4] at hh
    nlinarith
  have hs : (d-1)^(3*r)≤((d+1)^3)^r:=by rw [←pow_mul];exact Nat.pow_le_pow_left (by omega) _
  calc
    _=2*(d+1)*(2*r+2)^2*((d-1)^(3*r)*(d-1)):=by rw [pow_succ (d-1) (3*r)]
    _≤2*(d+1)*(4*4^r)*(((d+1)^3)^r*(d-1)):=by gcongr
    _=_:=by simp only [base,mul_pow];ring

theorem radius_bound (d : ℕ) (γ η : ℝ) (hγ : 0≤γ) (hη : 0<η) (h1 : η≤1) :
    (base d:ℝ)^(radius d γ η)≤η^(-γ) := by
  have hi : 1≤η⁻¹ := (one_le_inv₀ hη).2 h1
  have hd : 3≤base d+1:=by
    unfold base
    have hpos : 0<(d+1)^3:=by positivity
    omega
  have hm : 1≤Nat.floor η⁻¹ := (Nat.one_le_floor_iff _).2 hi
  have hh:=LocalLaw.logarithmicRadius_power_bound γ (base d+1) (Nat.floor η⁻¹) hγ hd hm
  simp only [Nat.add_sub_cancel] at hh
  rw [Real.rpow_neg hη.le,←Real.inv_rpow hη.le]
  exact hh.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (inv_nonneg.mpr hη.le)) hγ)

theorem actual_tree_scale {N d : ℕ} (j K : ℕ) (γ η : ℝ) (hd : 3≤d) (hN : 0<N)
    (hγ : 0≤γ) (hη : 0<η) (h1 : η≤1) (hK : 2*radius d γ η+1≤K)
    (hbudget : 2*K*LocalLaw.RegularGraph.patternSwitchSlack d K≤N*d) :
    (𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
      if avoids g (LocalLaw.nonTreeCenters g.val (radius d γ η)) t then (0:ℝ) else 1)≤
      (((j+d*j)*8*(d+1)*(d-1):ℕ):ℝ)*η^(-γ)/(N:ℝ) := by
  refine (actual_local_failure (radius d γ η) K j hd hK hN hbudget).trans ?_
  have hh:=exponential d (radius d γ η)
  have hh' : ((2*(d+1)*(2*radius d γ η+2)^2*(d-1)^(3*radius d γ η+1):ℕ):ℝ)≤
      ((8*(d+1)*(d-1):ℕ):ℝ)*(base d:ℝ)^ (radius d γ η):=by exact_mod_cast hh
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs:=hh'.trans (mul_le_mul_of_nonneg_left (radius_bound d γ η hγ hη h1) (by positivity))
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (j+d*j))).trans_eq ?_
  push_cast;ring
#print axioms exponential
#print axioms radius_bound
#print axioms actual_tree_scale
end Vu.DefectActualLocalStarScale
