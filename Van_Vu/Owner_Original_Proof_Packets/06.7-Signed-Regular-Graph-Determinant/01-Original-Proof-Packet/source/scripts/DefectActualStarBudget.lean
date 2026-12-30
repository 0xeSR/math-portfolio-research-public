import scripts.DefectActualIntegratedStarLoss
import LocalLaw.PatternParameters
import LocalLaw.BadCenterAsymptotics
/-! Discharge the integer pattern budget uniformly over the whole
physical band eta >= 1/N. Thus no N/eta hypotheses on finite pattern
counts remain in the integrated actual local tree-failure bound. -/
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
open Vu.DefectActualLocalStarScale Vu.DefectActualIntegratedStarLoss
namespace Vu.DefectActualStarBudget
def depth (N d : ℕ) (γ : ℝ):=LocalLaw.logarithmicRadius γ (base d+1) N
def budget (N d : ℕ) (γ : ℝ):=2*depth N d γ+1
theorem base_three (d : ℕ) : 3≤base d+1:=by
  unfold base
  have hp : 0<(d+1)^3:=by positivity
  omega
theorem monotone_depth (d : ℕ) (γ : ℝ) (hγ : 0≤γ) {M N : ℕ} (hM : 0<M) (hMN : M≤N):
    depth M d γ≤depth N d γ:=by
  unfold depth LocalLaw.logarithmicRadius
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg ?_)
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast hMN)) hγ
  · exact_mod_cast (show 1≤base d+1-1 by have:=base_three d;omega)
theorem actual_max_depth (N d : ℕ) (γ η : ℝ) (hN : 0<N) (hγ : 0≤γ)
    (hη : 1/(N:ℝ)≤η) (hη1 : η≤1) : 2*radius d γ η+1≤budget N d γ:=by
  have hn : (0:ℝ)<N:=by exact_mod_cast hN
  have hp : 0<η:=lt_of_lt_of_le (one_div_pos.mpr hn) hη
  have hi : η⁻¹≤(N:ℝ):=by
    apply (inv_le_comm₀ hp hn).mpr
    simpa only [one_div] using hη
  have hm : 0<Nat.floor η⁻¹:=(Nat.one_le_floor_iff _).mpr ((one_le_inv₀ hp).mpr hη1)
  have hf : Nat.floor η⁻¹≤N:=by exact_mod_cast (Nat.floor_le (inv_nonneg.mpr hp.le)).trans hi
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (monotone_depth d γ hγ hm hf)) 1
theorem coefpos (d : ℕ) (γ : ℝ) (hγ : 0≤γ) : 0≤LocalLaw.structuralRadiusCoefficient (base d+1) (4*γ):=by
  unfold LocalLaw.structuralRadiusCoefficient
  apply div_nonneg (by positivity) (Real.log_nonneg ?_)
  have h : 1≤base d+1-1:=by have hh:=base_three d;omega
  exact_mod_cast h
theorem cap_slope (N d : ℕ) (γ : ℝ) (hγ : 0≤γ) (hN : 1≤N):
    (budget N d γ:ℝ) ≤
       2*LocalLaw.structuralRadiusCoefficient (base d+1) (4*γ)*Real.log (N:ℝ)+1:=by
  have hh:=LocalLaw.structuralRadius_le_log (base d+1) N (4*γ) (base_three d) (by positivity) hN
  rw [show 4*γ/4=γ by ring] at hh
  change (↑(2*depth N d γ+1):ℝ)≤_
  have hr : (depth N d γ:ℝ)≤LocalLaw.structuralRadiusCoefficient (base d+1) (4*γ)*Real.log (N:ℝ):=hh
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith only [hr]
theorem eventually_budget (d : ℕ) (γ : ℝ) (hd : 3≤d) (hγ : 0≤γ):
    ∀ᶠ N : ℕ in atTop,2*budget N d γ*LocalLaw.RegularGraph.patternSwitchSlack d (budget N d γ)≤N*d:=by
  have h := LocalLaw.eventually_pattern_switching_budget d
    (2*LocalLaw.structuralRadiusCoefficient (base d+1) (4*γ)) 1 (show 0<d by omega)
    (mul_nonneg zero_le_two (coefpos d γ hγ)) zero_le_one
  exact (h.and (eventually_ge_atTop (1:ℕ))).mono (fun N hN=>hN.1 (budget N d γ) (cap_slope N d γ hγ hN.2))
theorem integrated_no_budget (d j k : ℕ) (γ δ : ℝ) (hd : 3≤d)
    (hγ : 0≤γ) (hδ : 0<δ) (hp : γ+δ*(k:ℝ)<1):
    ∀ᶠ N : ℕ in atTop,∀ lo hi : ℝ,1/(N:ℝ)≤lo → lo≤hi → hi≤1 →
      (∫ η in lo..hi,(N:ℝ)*Real.log (1+1/η)^k*loss N d j γ η)≤
        ((((j+d*j)*8*(d+1)*(d-1):ℕ):ℝ)*((2:ℝ)^δ/δ)^k)*(hi^(1-(γ+δ*(k:ℝ)))/(1-(γ+δ*(k:ℝ)))):=by
  filter_upwards [eventually_budget d γ hd hγ,eventually_ge_atTop 1] with N hb hN
  intro lo hi hlo hlh hhi
  have hn : 0<N:=by omega
  exact integrated N d j k _ γ δ lo hi hd hn hγ hδ hp
    ((one_div_pos.mpr (by exact_mod_cast hn)).trans_le hlo) hlh hhi
    (fun η hη=>actual_max_depth N d γ η hn hγ (hlo.trans hη.1) (hη.2.trans hhi)) hb
#print axioms actual_max_depth
#print axioms eventually_budget
#print axioms integrated_no_budget
end Vu.DefectActualStarBudget
