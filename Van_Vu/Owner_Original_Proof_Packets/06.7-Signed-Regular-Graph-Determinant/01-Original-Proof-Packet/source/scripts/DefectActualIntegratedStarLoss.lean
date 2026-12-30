import scripts.DefectActualLocalStarScale
/-! Integrated local tree-failure cost for actual graph and root-star proposals
on a mesoscopic band. Numeric radius budgets are explicit; there is no
hypothesis estimating probabilities or the size of an exceptional graph set. -/
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
open Vu.DefectActualStarSurgery Vu.DefectActualStarWitness Vu.DefectUniformGraphEndpoint
open Vu.DefectActualLocalStarScale Vu.DefectErrorLedger
namespace Vu.DefectActualIntegratedStarLoss
def loss (N d j : ℕ) (γ η : ℝ):ℝ:=𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
  if avoids g (LocalLaw.nonTreeCenters g.val (radius d γ η)) t then 0 else 1

theorem loss_nonnegative (N d j : ℕ) (γ η : ℝ) : 0≤loss N d j γ η :=
  Finset.expect_nonneg (fun _ _=>Finset.expect_nonneg (fun _ _=>by split <;> norm_num))

theorem weighted (N d j k K : ℕ) (γ δ η : ℝ) (hd : 3≤d) (hN : 0<N) (hγ : 0≤γ)
    (hδ : 0<δ) (hη : 0<η) (hη1 : η≤1) (hK : 2*radius d γ η+1≤K)
    (hbudget : 2*K*LocalLaw.RegularGraph.patternSwitchSlack d K≤N*d) :
    (N:ℝ)*Real.log (1+1/η)^k*loss N d j γ η ≤
    (((j+d*j)*8*(d+1)*(d-1):ℕ):ℝ)*((2:ℝ)^δ/δ)^k*η^(-(γ+δ*(k:ℝ))) := by
  have h:=actual_tree_scale j K γ η hd hN hγ hη hη1 hK hbudget
  have h0 : (0:ℝ)≤Real.log (1+1/η):=Real.log_nonneg (by linarith [one_div_nonneg.mpr hη.le])
  have hn : (N:ℝ)≠0:=by exact_mod_cast hN.ne'
  let A:ℝ:=(((j+d*j)*8*(d+1)*(d-1):ℕ):ℝ)
  have ha : 0≤A:=by dsimp [A];positivity
  calc
    _ ≤ (N:ℝ)*Real.log (1+1/η)^k*(A*η^(-γ)/(N:ℝ)) :=mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.log (1+1/η)^k*(A*η^(-γ)) :=by field_simp;ring
    _ ≤ (((2:ℝ)^δ/δ)^k*η^(-δ*(k:ℝ)))*(A*η^(-γ)) :=
      mul_le_mul_of_nonneg_right (log_factor_absorbed η δ k hη hη1 hδ) (by positivity)
    _ = _ :=by rw [show -(γ+δ*(k:ℝ))= -δ*(k:ℝ)+(-γ) by ring, Real.rpow_add hη];ring

theorem integrated (N d j k K : ℕ) (γ δ lo hi : ℝ) (hd : 3≤d) (hN : 0<N)
    (hγ : 0≤γ) (hδ : 0<δ) (hp : γ+δ*(k:ℝ)<1) (hlo : 0<lo) (hlh : lo≤hi) (hhi : hi≤1)
    (hK : ∀ η∈Icc lo hi,2*radius d γ η+1≤K)
    (hbudget : 2*K*LocalLaw.RegularGraph.patternSwitchSlack d K≤N*d) :
    (∫ η in lo..hi,(N:ℝ)*Real.log (1+1/η)^k*loss N d j γ η)≤
      ((((j+d*j)*8*(d+1)*(d-1):ℕ):ℝ)*((2:ℝ)^δ/δ)^k)*(hi^(1-(γ+δ*(k:ℝ)))/(1-(γ+δ*(k:ℝ)))) := by
  let p:=γ+δ*(k:ℝ)
  let A:ℝ:=(((j+d*j)*8*(d+1)*(d-1):ℕ):ℝ)*((2:ℝ)^δ/δ)^k
  have ha : 0≤A:=by dsimp [A];positivity
  have hcomp : (∫ η in lo..hi,(N:ℝ)*Real.log (1+1/η)^k*loss N d j γ η)≤
      ∫ η in lo..hi,A*η^(-p) :=by
    rw [intervalIntegral.integral_of_le hlh,intervalIntegral.integral_of_le hlh]
    have hcont : ContinuousOn (fun η:ℝ=>A*η^(-p)) (Icc lo hi) :=
      continuousOn_const.mul (continuousOn_id.rpow_const (fun η h=>Or.inl (hlo.trans_le h.1).ne'))
    apply integral_mono_of_nonneg _ (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      have hη0:=hlo.trans hη.1
      have hz:=Real.log_nonneg (show 1≤1+1/η by linarith [one_div_nonneg.mpr hη0.le])
      exact mul_nonneg (by positivity) (loss_nonnegative _ _ _ _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact weighted _ _ _ _ _ _ _ _ hd hN hγ hδ (hlo.trans hη.1) (hη.2.trans hhi)
        (hK _ ⟨hη.1.le,hη.2⟩) hbudget
  rw [intervalIntegral.integral_const_mul] at hcomp
  exact hcomp.trans (mul_le_mul_of_nonneg_left (integrable_power_bound lo hi p hlo.le hp) ha)
#print axioms weighted
#print axioms integrated
end Vu.DefectActualIntegratedStarLoss
