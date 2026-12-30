import scripts.DefectActualCommonStarScale
/-! Actual common rooted-tiling geometry weighted exceptional mass,
with the complete N/eta uniformity and a vanishing small-height limit. -/
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
open Vu.DefectActualCommonStarScale Vu.DefectUniformGraphEndpoint Vu.DefectErrorLedger
namespace Vu.DefectActualCommonStarIntegral
def con (d j k : ℕ) (δ : ℝ):ℝ:=(c₁ d j+c₂ d j)*((2:ℝ)^δ/δ)^k
def powCost (γ δ : ℝ) (k : ℕ):ℝ:=2*γ+δ*(k:ℝ)
def envelope (d j k : ℕ) (γ δ hi : ℝ):ℝ:=
  con d j k δ*(hi^(1-powCost γ δ k)/(1-powCost γ δ k))
theorem weighted_point (d j k : ℕ) (γ δ : ℝ) (hd : 3≤d) (hγ : 0≤γ) (hδ : 0<δ):
    ∀ᶠ N:ℕ in atTop,Nonempty (RegularGraph N d)→∀ η:ℝ,1/(N:ℝ)≤η → η≤1 →
      (N:ℝ)*Real.log (1+1/η)^k*bad N d j γ η≤con d j k δ*η^(-powCost γ δ k):=by
  filter_upwards [eventual_common_point d j γ hd hγ,eventually_ge_atTop (1:ℕ)] with N hc hN
  intro hg η hη h1
  have hn : 0<(N:ℝ):=by exact_mod_cast hN
  have hp:= (one_div_pos.mpr hn).trans_le hη
  have hl : 0≤Real.log (1+1/η):=Real.log_nonneg (by linarith [one_div_nonneg.mpr hp.le])
  let A:=c₁ d j+c₂ d j
  have hA : 0≤A:=by dsimp [A,c₁,c₂];positivity
  calc
    _≤(N:ℝ)*Real.log (1+1/η)^k*(A*η^(-2*γ)/(N:ℝ)):=
      mul_le_mul_of_nonneg_left (hc hg η hη h1) (by positivity)
    _=Real.log (1+1/η)^k*(A*η^(-2*γ)):=by field_simp;ring
    _≤(((2:ℝ)^δ/δ)^k*η^(-δ*(k:ℝ)))*(A*η^(-2*γ)):=
      mul_le_mul_of_nonneg_right (log_factor_absorbed η δ k hp h1 hδ) (by positivity)
    _=_:=by unfold con powCost;rw [show -(2*γ+δ*(k:ℝ))= -δ*(k:ℝ)+(-2*γ) by ring,Real.rpow_add hp];dsimp [A];ring
theorem actual_integrated (d j k : ℕ) (γ δ : ℝ) (hd : 3≤d) (hγ : 0≤γ) (hδ : 0<δ)
    (hp : powCost γ δ k<1):
    ∀ᶠ N:ℕ in atTop,Nonempty (RegularGraph N d)→∀ lo hi:ℝ,1/(N:ℝ)≤lo → lo≤hi → hi≤1 →
      (∫ η in lo..hi,(N:ℝ)*Real.log (1+1/η)^k*bad N d j γ η)≤envelope d j k γ δ hi:=by
  filter_upwards [weighted_point d j k γ δ hd hγ hδ,eventually_ge_atTop (1:ℕ)] with N hw hN
  intro hg lo hi hlo hlh hhi
  have hn : 0<(N:ℝ):=by exact_mod_cast hN
  have h0:0<lo:=(one_div_pos.mpr hn).trans_le hlo
  have hcon : 0≤con d j k δ:=by unfold con c₁ c₂;positivity
  have he : (∫η in lo..hi,(N:ℝ)*Real.log (1+1/η)^k*bad N d j γ η)≤
      ∫η in lo..hi,con d j k δ*η^(-powCost γ δ k):=by
    rw [intervalIntegral.integral_of_le hlh,intervalIntegral.integral_of_le hlh]
    have hcont : ContinuousOn (fun η:ℝ=>con d j k δ*η^(-powCost γ δ k)) (Icc lo hi):=
      continuousOn_const.mul (continuousOn_id.rpow_const (fun η h=>Or.inl (h0.trans_le h.1).ne'))
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      have hl : 0≤Real.log (1+1/η):=Real.log_nonneg (by linarith [one_div_nonneg.mpr (h0.trans hη.1).le])
      have hb : 0≤bad N d j γ η:=Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))
      positivity
    · exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact hw hg η (hlo.trans hη.1.le) (hη.2.trans hhi)
  rw [intervalIntegral.integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (integrable_power_bound lo hi _ h0.le hp) hcon)
theorem envelope_vanish (d j k : ℕ) (γ δ : ℝ) (hp : powCost γ δ k<1):
    Tendsto (envelope d j k γ δ) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  let a:=1-powCost γ δ k
  have ha : 0<a:=sub_pos.mpr hp
  have ht : Tendsto (fun H:ℝ=>H^a) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have h : ContinuousAt (fun H:ℝ=>H^a) 0:=continuousAt_id.rpow_const (Or.inr ha.le)
    simpa only [Real.zero_rpow ha.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [envelope,a,zero_div,mul_zero] using (ht.div_const a).const_mul (con d j k δ)
#print axioms actual_integrated
#print axioms envelope_vanish
end Vu.DefectActualCommonStarIntegral
