import scripts.DefectActualGraphFirstVariance
import scripts.DefectActualSourceDirectedCaps
import scripts.DefectActualEdgeWard
/-! The graphwise directed variance in its exact normalized form.
The root second moment is under the uniform vertex law, the own-edge
term is under a uniform oriented edge, and non-tree geometry is charged
by one uniformly marked vertex with a one-unit radius buffer. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualGraphFirstVariance Vu.DefectActualDirectedEnergyAbsorb Vu.DefectActualPhysicalForcingBudget
  Vu.DefectActualStarDirectedRecurrence Vu.DefectActualRegularSwitchLaw Vu.DefectActualNonbacktrackingCavity
  Vu.DefectActualSourceDirectedCaps Vu.DefectActualComplexNBInverse Vu.DefectActualStarMomentTransport
namespace Vu.DefectActualNormalizedFirstVariance
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def bad (G:Graph N d) (r:ℕ) (u:Fin N):ℝ:=if (graphBall G.val u (r+2)).IsTree then 0 else 1
def avg (G:Graph N d) (f:Fin N→Fin N→ℝ):ℝ:=𝔼 e:OrientedEdge G,f e.1 e.2.val
theorem orientation (G:Graph N d) (f:Fin N→Fin N→ℝ):
    avg G f=sumE G f/((N:ℝ)*(d:ℝ)):=by
  unfold avg sumE
  rw [Fintype.expect_eq_sum_div_card,orientedEdge_card,Fintype.sum_sigma,Nat.cast_mul]
  congr 1
  have hw(a:Fin N):(∑b:G.val.neighborSet a,f a b.val)=∑b∈G.val.neighborFinset a,f a b:=
    (Finset.sum_subtype _ (fun x=>G.val.mem_neighborFinset a x) (f a)).symm
  simp_rw [hw];exact neighbor_swap G f
theorem vertices (G:Graph N d) (hd:0<d) (f:Fin N→ℝ):avg G (fun u _=>f u)=𝔼 u:Fin N,f u:=by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  exact Vu.DefectActualEdgeWard.one_endpoint_real G hd f false
theorem incident (G:Graph N d) (hd:0<d) (hN:0<N) (f:Fin N→Fin N→ℝ):
    (𝔼 u:Fin N,∑w∈G.val.neighborFinset u,f w u)=(d:ℝ)*avg G f:=by
  rw [orientation,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  unfold sumE;field_simp;ring
theorem total (G:Graph N d) (hd:0<d) (hN:0<N) (r:ℕ) (z:ℂ) (K δ:ℝ):
    avg G (rowCost G z (T G r) K δ)≤weight d*2*((d:ℝ)^2*(𝔼 u:Fin N,Vu.DefectActualSingleRootEnergy.energy G z u)+
      (d:ℝ)^2*K^2*avg G (score G z (T G r)))+(1+(d:ℝ))^2*δ^2*(𝔼 u:Fin N,bad G r u):=by
  let U:=Vu.DefectActualSingleRootEnergy.energy G z
  let V:=fun u=>∑w∈G.val.neighborFinset u,score G z (T G r) w u
  let Z:=(1+(d:ℝ))^2*δ^2
  let P:=fun u=>weight d*2*((d:ℝ)^2*U u+(d:ℝ)*K^2*V u)+Z*bad G r u
  have hU(u:Fin N):0≤U u:=by
    apply Finset.sum_nonneg;intro x _;apply Finset.sum_nonneg;intro y _;split <;> first | exact le_rfl | exact Vu.DefectActualTruncatedSelfEnergy.nonneg _
  have hV(u:Fin N):0≤V u:=Finset.sum_nonneg (fun w _=>spos _ _ _ _ _)
  have hb(u:Fin N):0≤bad G r u:=by unfold bad;split <;> norm_num
  have hZ:0≤Z:=by dsimp [Z];positivity
  have hW:0≤weight d:=by unfold weight;positivity
  have hrow(e:OrientedEdge G):rowCost G z (T G r) K δ e.1 e.2.val≤P e.1:=by
    by_cases hc:clean G (T G r) e.1 e.2.val
    · simp only [rowCost,if_pos hc,P,U,V];exact le_add_of_nonneg_right (mul_nonneg hZ (hb _))
    · have hn:¬(graphBall G.val e.1 (r+2)).IsTree:=fun ht=>hc (local_clean G r e.1 e.2.val e.2.property ht)
      simp only [rowCost,if_neg hc,P,bad,if_neg hn,mul_one]
      apply le_add_of_nonneg_left
      exact mul_nonneg (mul_nonneg hW (by norm_num)) (add_nonneg (mul_nonneg (sq_nonneg _) (hU _)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hV _)))
  have hw:avg G (rowCost G z (T G r) K δ)≤avg G (fun u _=>P u):=Finset.expect_le_expect (fun e _=>hrow e)
  rw [vertices G hd] at hw
  simp only [P,Finset.expect_add_distrib,←Finset.mul_expect] at hw
  have hr:(𝔼 u:Fin N,V u)=(d:ℝ)*avg G (score G z (T G r)):=incident G hd hN _
  rw [hr] at hw
  exact hw.trans_eq (by dsimp only [U,Z];ring)
theorem full (G:Graph N d) (d₃:3≤d) (hN:0<N) (r l R:ℕ) (η a C:ℝ) (hη:0<η) (hr:r≤l) (hR:4*l+1≤R)
    (hg:∀o,graphBallExcess G.val o R≤1)
    (hp:RealSourceLocalLawAt (by omega) a l C (Vu.DefectActualTreeCavityNormalization.param d η) (G:LocalLaw.RegularGraph N d))
    (hn:Vu.DefectActualComplexNBInverse.good G):
    let z:=(η:ℂ)*Complex.I
    let E:=Vu.DefectActualHYMarkedDeletion.err d r η (Vu.DefectActualLiteralSourceCaps.error a C d N l (Vu.DefectActualTreeCavityNormalization.param d η))
    let δ:=16*E
    2*(2*E)≤1/2→0≤δ→δ≤1→2*δ≤‖Vu.DefectKestenMcKayCavityGlue.g d η‖→
    Vu.DefectActualNativeNBInverse.factor d*(2*δ^2)*(d:ℝ)^2≤1/2→
    avg G (fun u v=>‖xfield G η (T G r) u v‖^2)≤2*Vu.DefectActualNativeNBInverse.factor d*
      (weight d*2*((d:ℝ)^2*(𝔼 u:Fin N,Vu.DefectActualSingleRootEnergy.energy G z u)+
       (d:ℝ)^2*1^2*avg G (score G z (T G r)))+(1+(d:ℝ))^2*δ^2*(𝔼 u:Fin N,bad G r u)):=by
  intro z E δ hsmall hδ hδ1 hlow habs
  have hh:=literal G r l R η a C d₃ hη hr hR hg hp hsmall hlow
  have hw:=Vu.DefectActualGraphFirstVariance.actual G d₃ η hη (T G r) 1 δ (by norm_num) hδ hδ1 hh.1 hh.2 hn habs
  have hpos:0≤(N:ℝ)*(d:ℝ):=by positivity
  have h₁:=div_le_div_of_nonneg_right hw hpos
  rw [mul_div_assoc,←orientation] at h₁
  have he:avg G (fun u v=>‖xfield G η (T G r) u v‖^2)≤2*Vu.DefectActualNativeNBInverse.factor d*avg G (rowCost G z (T G r) 1 δ):=by
    rwa [orientation] 
  exact he.trans (mul_le_mul_of_nonneg_left (total G (by omega) hN r z 1 δ) (by unfold Vu.DefectActualNativeNBInverse.factor;positivity))
#print axioms orientation
#print axioms total
#print axioms full
end Vu.DefectActualNormalizedFirstVariance
