import scripts.DefectActualHYEnvelopeLimit
/-! The common graph/mark radius is no larger than the single native HY
local-law radius on the entire height interval simultaneously. That radius
in turn fits its fourfold structural budget. -/
noncomputable section
open LocalLaw Filter
open scoped Classical Topology
open Vu.DefectActualStarBudget Vu.DefectActualLocalStarScale
namespace Vu.DefectActualHYRadiusWindow
theorem radii (d N:ℕ) (γ β η:ℝ) (hd:3≤d) (hN:0<N) (hγ:0≤γ) (hβ:γ≤β)
    (hη:1/(N:ℝ)≤η) (h1:η≤1): radius d γ η≤logarithmicRadius β d N:=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hp:0<η:=(one_div_pos.mpr hn).trans_le hη
  have hi:η⁻¹≤(N:ℝ):=by
    apply (inv_le_comm₀ hp hn).mpr
    simpa only [one_div] using hη
  have hm:0<Nat.floor η⁻¹:=(Nat.one_le_floor_iff _).mpr ((one_le_inv₀ hp).mpr h1)
  have hf:Nat.floor η⁻¹≤N:=by exact_mod_cast (Nat.floor_le (inv_nonneg.mpr hp.le)).trans hi
  refine (monotone_depth d γ hγ hm hf).trans ?_
  unfold depth logarithmicRadius;apply Nat.floor_mono
  have hbase:(d-1:ℕ)≤base d:=by
    unfold base
    have hp:0<d+1:=by omega
    have hu:(d+1)≤(d+1)^3:=by simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1≤3 by decide)
    omega
  have hq:(1:ℝ)<((d-1:ℕ):ℝ):=by exact_mod_cast (show 1<d-1 by omega)
  have hlog:0≤Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have hden:Real.log ((d-1:ℕ):ℝ)≤Real.log (base d:ℝ):=Real.log_le_log (by linarith : 0<((d-1:ℕ):ℝ)) (by exact_mod_cast hbase)
  simp only [Nat.add_sub_cancel]
  exact div_le_div₀ (mul_nonneg (hγ.trans hβ) hlog) (mul_le_mul_of_nonneg_right hβ hlog) (Real.log_pos hq) hden
theorem eventual_margin (d:ℕ) (β c:ℝ) (hd:3≤d) (hβ:0<β) (hβc:β≤c/32):
    ∀ᶠ N:ℕ in atTop,4*logarithmicRadius β d N+1≤logarithmicRadius (c/4) d N:=by
  let q:ℝ:=((d-1:ℕ):ℝ)
  have hq:1<q:=by dsimp [q];exact_mod_cast (show 1<d-1 by omega)
  have hlog:0<Real.log q:=Real.log_pos hq
  have hx:Tendsto (fun N:ℕ=>Real.log (N:ℝ)/Real.log q) atTop atTop:=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog
  filter_upwards [hx.eventually_ge_atTop (1/β)] with N hN
  let x:=Real.log (N:ℝ)/Real.log q
  have hn:1≤β*x:=by
    have hh:=mul_le_mul_of_nonneg_left hN hβ.le
    field_simp [hβ.ne'] at hh
    simpa only [x,←mul_div_assoc] using hh
  have hx0:0≤x:=(one_div_pos.mpr hβ).le.trans hN
  have hh:β*x≤c/32*x:=mul_le_mul_of_nonneg_right hβc hx0
  have hf : ((logarithmicRadius β d N:ℕ):ℝ)≤β*x:=by
    unfold logarithmicRadius;change (↑⌊β * Real.log (N:ℝ)/Real.log q⌋₊:ℝ)≤_
    rw [show β*Real.log (N:ℝ)/Real.log q=β*x by dsimp [x];ring]
    exact Nat.floor_le (mul_nonneg hβ.le hx0)
  apply Nat.le_floor
  push_cast
  change 4*(logarithmicRadius β d N:ℝ)+1≤(c/4)*Real.log (N:ℝ)/Real.log q
  rw [show c/4*Real.log (N:ℝ)/Real.log q=c/4*x by dsimp [x];ring]
  linarith
#print axioms radii
#print axioms eventual_margin
end Vu.DefectActualHYRadiusWindow
