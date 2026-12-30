import scripts.DefectActualOrdinaryBoundaryFlux
/-! Genuine asymptotic common-event estimate: multiplied by N and any
fixed logarithmic loss (e.g. from the universal switch log cap), actual
geometry crossing flux goes to zero. No stochastic hypotheses. -/
noncomputable section
open Filter Topology
open scoped BigOperators Classical Topology
open Vu.DefectActualBicyclicFlux Vu.DefectActualStarSurgery Vu.DefectActualStarBoundaryFlux
namespace Vu.DefectActualOrdinaryFluxLimit
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualOrdinaryBoundaryFlux
def flux (N d R : ℕ) (q : Proposal N d→Prop) : ℝ:=
  𝔼 s : Proposal N d,if good R (graphOf s) ∧ ¬good R (moved q s) then 1 else 0

theorem flux_nonneg (N d R : ℕ) (q : Proposal N d→Prop) : 0≤flux N d R q :=
  Finset.expect_nonneg (fun _ _=>by split <;> norm_num)

theorem weighted_flux_bound (d k : ℕ) (c : ℝ) (hd : 3≤d) (hc : 0≤c) (hc1 : c<1)
    (q : (N:ℕ)→Proposal N d→Prop) :
    let M:=(2:ℕ)
    let rho:=LocalLaw.structuralRadiusCoefficient d c
    let C:=LocalLaw.bicyclicFamilyConstant d c
    ∀ᶠ N : ℕ in atTop,
      (N:ℝ)*Real.log (N:ℝ)^k*flux N d (LocalLaw.logarithmicRadius (c/4) d N) (q N)≤
        ((M:ℝ)*(4*rho+1)*C)*Real.log (N:ℝ)^(k+8)*(N:ℝ)^c/(N:ℝ) := by
  dsimp only
  filter_upwards [LocalLaw.eventually_bicyclic_family_budget d c 1 hd hc hc1 (by norm_num),
    LocalLaw.eventually_log_ge_nat 1,Filter.eventually_ge_atTop 1] with N hb hlog hN
  let R:=LocalLaw.logarithmicRadius (c/4) d N
  let z:=Real.log (N:ℝ)
  let rho:=LocalLaw.structuralRadiusCoefficient d c
  let C:=LocalLaw.bicyclicFamilyConstant d c
  let M:ℝ:=2
  let T:ℝ:=(((R+1)^4*(4*R+2)^3:ℕ):ℝ)*
      (2*(((d^d:ℕ):ℝ)^8)*(((d-1:ℕ):ℝ)^(4*R+1)))
  have hn : 0<(N:ℝ) :=by exact_mod_cast hb.1
  have hz : 0≤z:=by change 0≤Real.log (N:ℝ);linarith
  have hr0:=LocalLaw.structuralRadius_le_log d N c hd hc hN
  have hr : ((4*R+1:ℕ):ℝ)≤(4*rho+1)*z := by
    change (R:ℝ)≤rho*z at hr0
    change 1≤z at hlog
    push_cast
    nlinarith
  have hT : T≤C*z^7*(N:ℝ)^c:=LocalLaw.bicyclic_family_numerator_bound d N c hd hc hN hlog
  have hflux:=compact_flux R (q N) hb.1 (by omega)
  rw [source_mass] at hflux
  have hbmass:=LocalLaw.RegularGraph.ball_excess_two_mass_bound R hb.1 (by omega : 2≤d) hb.2.1
  have hbound:=hflux.trans (mul_le_mul_of_nonneg_left hbmass (by positivity))
  have h' : flux N d R (q N)≤M*((4*R+1:ℕ):ℝ)/(N:ℝ)*(T/(N:ℝ)):=by
    unfold flux
    refine hbound.trans_eq ?_
    dsimp only [T,M]
    ring
  have hM : 0≤M:=by dsimp [M];positivity
  have hT0 : 0≤T:=by dsimp [T];positivity
  calc
    _ ≤ (N:ℝ)*z^k*(M*((4*R+1:ℕ):ℝ)/(N:ℝ)*(T/(N:ℝ))) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = M*z^k*(((4*R+1:ℕ):ℝ)*T)/(N:ℝ) :=by field_simp;ring
    _ ≤ M*z^k*(((4*rho+1)*z)*(C*z^7*(N:ℝ)^c))/(N:ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hr hT hT0 (by exact (Nat.cast_nonneg _).trans hr)) (by positivity)) hn.le
    _ = _ := by rw [pow_add];dsimp only [rho,C,M,z];ring

theorem actual_scaled_flux_vanish (d k : ℕ) (c : ℝ) (hd : 3≤d) (hc : 0≤c) (hc1 : c<1)
    (q : (N:ℕ)→Proposal N d→Prop) :
    Tendsto (fun N : ℕ=>(N:ℝ)*Real.log (N:ℝ)^k*
      flux N d (LocalLaw.logarithmicRadius (c/4) d N) (q N)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let A:ℝ:=(2:ℝ)*(4*LocalLaw.structuralRadiusCoefficient d c+1)*LocalLaw.bicyclicFamilyConstant d c
  have hs:=LocalLaw.eventually_const_mul_log_rpow_le (2*A/ε) ((k+8:ℕ):ℝ) (1-c) (by linarith)
  filter_upwards [weighted_flux_bound d k c hd hc hc1 q,hs,Filter.eventually_ge_atTop 1]
    with N h hs hN
  have hn : 0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hz : 0≤Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have hnon : 0≤(N:ℝ)*Real.log (N:ℝ)^k*flux N d (LocalLaw.logarithmicRadius (c/4) d N) (q N) :=
    mul_nonneg (by positivity) (flux_nonneg _ _ _ _)
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
  refine h.trans_lt ?_
  rw [div_lt_iff₀ hn]
  have hpow:=Real.rpow_add hn (1-c) c
  rw [show 1-c+c=1 by ring,Real.rpow_one] at hpow
  rw [Real.rpow_natCast] at hs
  have hab : A*Real.log (N:ℝ)^(k+8)≤(ε/2)*(N:ℝ)^(1-c) := by
    calc _=(ε/2)*((2*A/ε)*Real.log (N:ℝ)^(k+8)):=by field_simp;ring
         _≤_:=mul_le_mul_of_nonneg_left hs (by positivity)
  have hsmall:=mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hn.le c)
  rw [mul_assoc (ε/2),←hpow] at hsmall
  exact hsmall.trans_lt (by nlinarith)
#print axioms actual_scaled_flux_vanish
end Vu.DefectActualOrdinaryFluxLimit
