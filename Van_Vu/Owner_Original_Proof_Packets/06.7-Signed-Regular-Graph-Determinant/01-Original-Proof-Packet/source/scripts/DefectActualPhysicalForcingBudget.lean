import scripts.DefectActualTruncatedSelfEnergy
import scripts.DefectActualDirectedEnergyAbsorb
/-! The complete forcing error in the graph's exact directed-bond
Schur recurrence is charged to the genuine original single-root
principal offdiagonal energy and the genuine ordinary-edge score.
No pair-of-roots graph mean is needed for this variance bound. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarMomentTransport Vu.DefectActualBondSelfEnergy Vu.DefectActualStarDirectedRecurrence
  Vu.DefectActualCavityPivot Vu.DefectActualTruncatedSelfEnergy Vu.DefectActualComplexNBInverse
  Vu.DefectUniformGraphEndpoint Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualPhysicalForcingBudget
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def score (G:Graph N d) (z:ℂ) (T:Fin N→Fin N→Prop) (w u:Fin N):ℝ:=
    if T w u then ‖cutR G z w u w u‖^2 else 0
theorem spos (G:Graph N d) (z:ℂ) (T:Fin N→Fin N→Prop) (w u:Fin N):0≤score G z T w u:=by unfold score;split <;> positivity
def clean (G:Graph N d) (T:Fin N→Fin N→Prop) (u v:Fin N):Prop:=T u v ∧ ∀w∈pred G u v,T w u
theorem actual (G:Graph N d) (hd:1≤d) (z:ℂ) (T:Fin N→Fin N→Prop) (K:ℝ) (_hK:0≤K)
    (hc:∀w u,T w u→‖cutR G z w u u w‖*‖(cutR G z w u u u)⁻¹‖≤K)
    (u v:Fin N) (hs:clean G T u v):
    trunc (adjacentErr G z u v)≤2*((d:ℝ)^2*Vu.DefectActualSingleRootEnergy.energy G z u+
      (d:ℝ)*K^2*∑w∈G.val.neighborFinset u,score G z T w u):=by
  let S:=pred G u v;let L:=G.val.neighborFinset u
  have subS:S⊆L:=Finset.erase_subset _ _
  have hcard:(S.card:ℝ)≤d:=by
    have h1:S.card≤L.card:=Finset.card_le_card subS
    have h2:L.card=d:=(SimpleGraph.card_neighborFinset_eq_degree _ _).trans (G.property.degree_eq u)
    exact_mod_cast h1.trans_eq h2
  have hcorr(w:Fin N)(hw:w∈S):trunc (corr G z w u)≤K^2*score G z T w u:=by
    have ht:=hs.2 w hw
    simp only [score,if_pos ht]
    apply (min_le_right ..).trans
    simp only [corr,div_eq_mul_inv,norm_mul]
    have h3:=mul_le_mul_of_nonneg_left (hc w u ht) (norm_nonneg (cutR G z w u w u))
    rw [←mul_assoc] at h3
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by ring)
  have hg:trunc (∑w∈S,corr G z w u)≤(d:ℝ)*K^2*∑w∈L,score G z T w u:=by
    have h1:=Finset.sum_le_sum (s:=S) hcorr
    rw [←Finset.mul_sum] at h1
    have h2:=Finset.sum_le_sum_of_subset_of_nonneg subS (f:=fun w=>score G z T w u) (fun w _ _=>spos _ _ _ _ _)
    have h3:=(finite S (fun w=>corr G z w u) d (by exact_mod_cast hd) hcard).trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg K))) (Nat.cast_nonneg _))
    exact h3.trans_eq (by ring)
  exact (sub _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (off_sum G hd u v z) hg) (by norm_num))
def xfield (G:Graph N d) (η:ℝ) (T:Fin N→Fin N→Prop) (u v:Fin N):ℂ:=
    if T u v then diag G ((η:ℂ)*Complex.I) u v-g d η else 0
theorem eq_B (G:Graph N d) (η:ℝ) (T:Fin N→Fin N→Prop) (u v:Fin N) (huv:G.val.Adj u v) (hs:clean G T u v):
    B (G:LocalLaw.RegularGraph N d) (xfield G η T) u v=
      B G (fun i j=>diag G ((η:ℂ)*Complex.I) i j-g d η) u v:=by
  rw [complex_nb G _ u v huv,complex_nb G _ u v huv]
  exact Finset.sum_congr rfl (fun w hw=>if_pos (hs.2 w hw))
theorem global_cap (G:Graph N d) (η δ:ℝ) (hd:3≤d) (hη:0<η) (hδ:0≤δ) (T:Fin N→Fin N→Prop)
    (ht:∀u v,T u v→‖diag G ((η:ℂ)*Complex.I) u v-g d η‖≤δ) (u v:Fin N) (huv:G.val.Adj u v):
    let x:=xfield G η T
    ‖x u v+((cavityU d η)^2:ℝ)*B (G:LocalLaw.RegularGraph N d) x u v‖≤(1+(d:ℝ))*δ:=by
  intro x
  have hX(i j:Fin N):‖x i j‖≤δ:=by
    by_cases h:T i j;rw [show x i j=_ from if_pos h];exact ht i j h
    rw [show x i j=0 from if_neg h,norm_zero];exact hδ
  let S:=pred G u v
  have hc:S.card≤d:=(Finset.card_le_card (Finset.erase_subset (v) (G.val.neighborFinset u))).trans_eq
    ((SimpleGraph.card_neighborFinset_eq_degree _ _).trans (G.property.degree_eq u))
  have hx:‖B (G:LocalLaw.RegularGraph N d) x u v‖≤(d:ℝ)*δ:=by
    rw [complex_nb G x u v huv]
    have he: (∑w∈S,‖x w u‖)≤∑_∈S,δ:=Finset.sum_le_sum (fun w _=>hX w u)
    simp only [Finset.sum_const,nsmul_eq_mul] at he
    exact (norm_sum_le _ _).trans (he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ))
  have hu:‖g d η‖≤1:=Vu.DefectActualOldMarkedCavity.cavity_norm d η hd hη
  have hU:‖(((cavityU d η)^2:ℝ):ℂ)‖≤1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rw [g,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hu
    nlinarith [sq_abs (cavityU d η),mul_self_le_mul_self (abs_nonneg (cavityU d η)) hu]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hB:=mul_le_mul hU hx (norm_nonneg _) zero_le_one
  nlinarith [hX u v]
#print axioms actual
#print axioms eq_B
#print axioms global_cap
end Vu.DefectActualPhysicalForcingBudget
