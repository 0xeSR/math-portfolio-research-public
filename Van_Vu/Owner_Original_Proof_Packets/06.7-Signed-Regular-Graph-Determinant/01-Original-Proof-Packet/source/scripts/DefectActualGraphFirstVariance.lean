import scripts.DefectActualPhysicalForcingBudget
/-! Graph-by-graph physical estimate for the entire capped variance
of directed diagonal cavity messages at positive imaginary heights.
Inputs are only local old-model eligibility, the uniform NB gap, and
numeric caps; all random forcing is isolated in native graph-observable
root energy, the own-bond energy, and the exceptional edge count. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarMomentTransport Vu.DefectActualBondSelfEnergy Vu.DefectActualStarDirectedRecurrence
  Vu.DefectActualComplexNBInverse Vu.DefectActualDirectedEnergyAbsorb Vu.DefectUniformGraphEndpoint
  Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPhysicalForcingBudget
namespace Vu.DefectActualGraphFirstVariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def weight (d:ℕ):ℝ:=8+(1+(d:ℝ))^2
def rowCost (G:Graph N d) (z:ℂ) (T:Fin N→Fin N→Prop) (K δ:ℝ) (u v:Fin N):ℝ:=
  if clean G T u v then weight d*2*((d:ℝ)^2*Vu.DefectActualSingleRootEnergy.energy G z u+
    (d:ℝ)*K^2*∑w∈G.val.neighborFinset u,score G z T w u) else (1+(d:ℝ))^2*δ^2
theorem residual (G:Graph N d) (d₃:3≤d) (η:ℝ) (hη:0<η) (T:Fin N→Fin N→Prop) (K δ:ℝ)
    (hK:0≤K) (hδ:0≤δ) (hδ1:δ≤1)
    (ht:∀u v,T u v→‖diag G ((η:ℂ)*Complex.I) u v-g d η‖≤δ)
    (hs:∀w u,T w u→‖cutR G ((η:ℂ)*Complex.I) w u u w‖*‖(cutR G ((η:ℂ)*Complex.I) w u u u)⁻¹‖≤K)
    (u v:Fin N) (huv:G.val.Adj u v):
    let x:=xfield G η T
    ‖x u v+((cavityU d η)^2:ℝ)*B (G:LocalLaw.RegularGraph N d) x u v‖^2≤
      rowCost G ((η:ℂ)*Complex.I) T K δ u v + (2*δ^2)*‖B G x u v‖^2:=by
  intro x
  let z:=(η:ℂ)*Complex.I
  let r:=x u v+((cavityU d η)^2:ℝ)*B (G:LocalLaw.RegularGraph N d) x u v
  let e:=adjacentErr G z u v
  have hg:‖r‖^2≤(1+(d:ℝ))^2*δ^2:=by
    have hw:=pow_le_pow_left₀ (norm_nonneg _) (global_cap G η δ d₃ hη hδ T ht u v huv) 2
    simpa only [mul_pow] using hw
  by_cases h:clean G T u v
  · have phys:=physical_residual G η hη u v huv d₃ 1 δ (Vu.DefectActualOldMarkedCavity.cavity_norm d η d₃ hη) (ht u v h.1)
    have hp:‖r‖≤(1+δ)*‖e‖+δ*‖B (G:LocalLaw.RegularGraph N d) x u v‖:=by
      rw [eq_B G η T u v huv h]
      dsimp only [r,x]
      rw [eq_B G η T u v huv h,show xfield G η T u v=diag G z u v-g d η from if_pos h.1]
      simpa only [one_pow,one_mul,e,z] using phys
    have hraw:‖r‖^2≤8*‖e‖^2+(2*δ^2)*‖B (G:LocalLaw.RegularGraph N d) x u v‖^2:=by
      let b:=δ*‖B (G:LocalLaw.RegularGraph N d) x u v‖
      have hh:‖r‖≤2*‖e‖+b:=hp.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith : 1+δ≤2) (norm_nonneg _)) _)
      have hr:=pow_le_pow_left₀ (norm_nonneg _) hh 2
      have hy:=sq_nonneg (2*‖e‖-b)
      dsimp only [b] at hr hy
      nlinarith only [hr,hy]
    have hw:0≤weight d:=by unfold weight;positivity
    have hclip:‖r‖^2≤weight d*trunc e+(2*δ^2)*‖B (G:LocalLaw.RegularGraph N d) x u v‖^2:=by
      by_cases he:‖e‖^2≤1
      · rw [show trunc e=‖e‖^2 from min_eq_right he]
        exact hraw.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by unfold weight;linarith [sq_nonneg (1+(d:ℝ))] : 8≤weight d) (sq_nonneg _)) _)
      · rw [show trunc e=1 from min_eq_left (le_of_not_ge he),mul_one]
        have hsmall:δ^2≤1:=by nlinarith [mul_self_le_mul_self hδ hδ1]
        have hh:=mul_le_mul_of_nonneg_left hsmall (sq_nonneg (1+(d:ℝ)))
        unfold weight;nlinarith only [hg,hh,mul_nonneg (show 0≤2*δ^2 by positivity) (sq_nonneg ‖B (G:LocalLaw.RegularGraph N d) x u v‖)]
    rw [rowCost,if_pos h]
    apply hclip.trans
    apply add_le_add_right
    exact (mul_le_mul_of_nonneg_left (Vu.DefectActualPhysicalForcingBudget.actual G (by omega) z T K hK hs u v h) hw).trans_eq (by ring)
  · rw [rowCost,if_neg h];exact hg.trans (le_add_of_nonneg_right (by positivity))
theorem actual (G:Graph N d) (d₃:3≤d) (η:ℝ) (hη:0<η) (T:Fin N→Fin N→Prop) (K δ:ℝ)
    (hK:0≤K) (hδ:0≤δ) (hδ1:δ≤1)
    (ht:∀u v,T u v→‖diag G ((η:ℂ)*Complex.I) u v-g d η‖≤δ)
    (hs:∀w u,T w u→‖cutR G ((η:ℂ)*Complex.I) w u u w‖*‖(cutR G ((η:ℂ)*Complex.I) w u u u)⁻¹‖≤K)
    (hg:Vu.DefectActualComplexNBInverse.good G)
    (habs:Vu.DefectActualNativeNBInverse.factor d*(2*δ^2)*(d:ℝ)^2≤1/2):
    energy (G:LocalLaw.RegularGraph N d) (xfield G η T)≤2*Vu.DefectActualNativeNBInverse.factor d*sumE G (rowCost G ((η:ℂ)*Complex.I) T K δ):=by
  have he:Real.sqrt (2*δ^2)^2=2*δ^2:=Real.sq_sqrt (by positivity)
  exact absorb G η hη hg _ _ (Real.sqrt (2*δ^2)) (fun u v huv=>by rw [he];exact residual G d₃ η hη T K δ hK hδ hδ1 ht hs u v huv) (by rw [he];exact habs)
#print axioms residual
#print axioms actual
end Vu.DefectActualGraphFirstVariance
