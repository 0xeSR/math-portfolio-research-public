import SpielmanGSWBalancedTailPotential
open Finset Submodule
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral SpielmanGSWBalancedTailScalar
noncomputable section
variable {E :Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n:ℕ}
lemma phase_step_identity (b:Fin n→E) (v:E) (K:ℝ) (V:Finset (Fin n))
    (z:Vec n) (p:Fin n) (hp:p∈alive z) (x a c α:ℝ)
    (hcent:α*a+(1-α)*(-c)=0) :
    α*Real.exp (a*⟪stepDisc b z p hp,v⟫_ℝ)*phasePhi b v K V z p hp (x+a)+
    (1-α)*Real.exp ((-c)*⟪stepDisc b z p hp,v⟫_ℝ)*phasePhi b v K V z p hp (x-c)=
    phasePhi b v K V z p hp x := by
  unfold phasePhi F
  linear_combination (Real.exp (K*energy (diffSpan b V) v/2) *
    Real.exp (-‖stepDisc b z p hp‖^2*(energy (diffSpan b V) v-energy (diffSpan b ((alive z).erase p)) v)/2)) *
    step_identity x ⟪stepDisc b z p hp,v⟫_ℝ a c α hcent

theorem expect_exp_tailPhi (hM:SourceMonotone) (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (center:ℝ) (fuel:ℕ)
    (z:Vec n) (old:Option (Fin n)) (V:Finset (Fin n)) (hz:bounded z) (hc:integerCount z)
    (hV:alive z⊆V) (hfuel:(alive z).card≤fuel) :
    expect b (fun w=>Real.exp (obs b v w-center)) fuel z old≤
      Real.exp (obs b v z-center)*tailPhi b v K V z old := by
  induction fuel generalizing z old V with
  | zero =>
    have hn:¬(alive z).Nonempty:=by intro h; have hh:=card_pos.mpr h; omega
    simp [expect,tailPhi,hn]
  | succ k ih =>
    by_cases h:(alive z).Nonempty
    · let p:=picked (alive z) h old
      let hp:=picked_mem (alive z) h old
      let S:=phaseSet (alive z) V old
      let α:=stepProb b z p hp
      let a:=stepPlus b z p hp
      let c:=stepMinus b z p hp
      let u:=stepDirection b z p hp
      let zp:=childPlus b z p hp
      let zm:=childMinus b z p hp
      have hS:alive z⊆S:=alive_subset_phase _ _ _ hV
      have hzP:=childPlus_bounded b z p hp hz
      have hzM:=childMinus_bounded b z p hp hz
      have hcP:=childPlus_integerCount b z p hp hz hc
      have hcM:=childMinus_integerCount b z p hp hz hc
      have hsP:=childPlus_subset b z p hp
      have hsM:=childMinus_subset b z p hp
      have hα:0≤α∧α≤1:=stepProb_bounds b z p hp
      have hkP:(alive zp).card≤k:=by change (alive (childPlus b z p hp)).card≤k; have hh:=childPlus_card_lt b z p hp; omega
      have hkM:(alive zm).card≤k:=by change (alive (childMinus b z p hp)).card≤k; have hh:=childMinus_card_lt b z p hp; omega
      have hpP:=child_tailPhi hM b v K hK hb S z zp hz hzP hc hcP p hp hsP hS
      have hpM:=child_tailPhi hM b v K hK hb S z zm hz hzM hc hcM p hp hsM hS
      have hzpp:zp p=z p+a:=by unfold zp childPlus update; rw [step_pivot,mul_one]
      have hzmp:zm p=z p-c:=by unfold zm childMinus update; rw [step_pivot,mul_one]; ring
      rw [hzpp] at hpP
      rw [hzmp] at hpM
      have hoP:obs b v zp=obs b v z+a*⟪stepDisc b z p hp,v⟫_ℝ:=obs_update _ _ _ _ _
      have hoM:obs b v zm=obs b v z+(-c)*⟪stepDisc b z p hp,v⟫_ℝ:=obs_update _ _ _ _ _
      rw [expect_unfold b _ k z old h,tailPhi,dif_pos h]
      change α*expect b _ k zp (some p)+(1-α)*expect b _ k zm (some p)≤
        Real.exp (obs b v z-center)*phasePhi b v K S z p hp (z p)
      calc
        _ ≤ α*(Real.exp (obs b v zp-center)*tailPhi b v K S zp (some p))+
              (1-α)*(Real.exp (obs b v zm-center)*tailPhi b v K S zm (some p)) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih zp (some p) S hzP hcP (hsP.trans hS) hkP) hα.1)
            (mul_le_mul_of_nonneg_left (ih zm (some p) S hzM hcM (hsM.trans hS) hkM) (sub_nonneg.mpr hα.2))
        _ ≤ α*(Real.exp (obs b v zp-center)*phasePhi b v K S z p hp (z p+a))+
              (1-α)*(Real.exp (obs b v zm-center)*phasePhi b v K S z p hp (z p-c)) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpP (Real.exp_nonneg _)) hα.1)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpM (Real.exp_nonneg _)) (sub_nonneg.mpr hα.2))
        _ = _ := by
          rw [hoP,hoM,show obs b v z+a*⟪stepDisc b z p hp,v⟫_ℝ-center=
            (obs b v z-center)+a*⟪stepDisc b z p hp,v⟫_ℝ by ring,
            show obs b v z+(-c)*⟪stepDisc b z p hp,v⟫_ℝ-center=
            (obs b v z-center)+(-c)*⟪stepDisc b z p hp,v⟫_ℝ by ring,Real.exp_add,Real.exp_add]
          linear_combination Real.exp (obs b v z-center)*
            phase_step_identity b v K S z p hp (z p) a c α (step_centered b z p hp)
    · simp [expect,h,tailPhi]

theorem actual_balanced_subgaussian (hM:SourceMonotone) (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (z:Vec n) (hz:bounded z) (hc:integerCount z) :
    expect b (fun w=>Real.exp (obs b v w-obs b v z)) n z none≤
      Real.exp (K*energy (diffSpan b (alive z)) v/2) := by
  have hk:(alive z).card≤n:=by simpa using card_le_univ (alive z)
  have hh:=expect_exp_tailPhi hM b v K hK hb (obs b v z) n z none (alive z) hz hc (Subset.refl _) hk
  rw [sub_self,Real.exp_zero,one_mul] at hh
  exact hh.trans (tailPhi_le hM b v K hK hb (alive z) z hz hc none (Subset.refl _))
theorem actual_balanced_subgaussian_norm (hM:SourceMonotone) (b:Fin n→E) (v:E) (K:ℝ) (hK:0≤K)
    (hb:∀i j,i≠j→‖b i-b j‖^2≤K) (z:Vec n) (hz:bounded z) (hc:integerCount z) :
    expect b (fun w=>Real.exp (obs b v w-obs b v z)) n z none≤Real.exp (K*‖v‖^2/2) := by
  apply (actual_balanced_subgaussian hM b v K hK hb z hz hc).trans
  exact Real.exp_le_exp.mpr (by gcongr; exact energy_le_norm _ _)
#print axioms actual_balanced_subgaussian
#print axioms actual_balanced_subgaussian_norm
end
end SpielmanGSWBalanced
