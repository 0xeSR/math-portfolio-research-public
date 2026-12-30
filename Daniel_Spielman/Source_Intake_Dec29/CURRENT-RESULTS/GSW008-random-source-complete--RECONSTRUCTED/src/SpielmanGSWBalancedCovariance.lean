import SpielmanGSWBalancedFiniteLaw
import SpielmanGSWCovarianceGeneral
import Mathlib.Tactic
open Finset Submodule
open scoped InnerProductSpace
namespace SpielmanGSWBalanced
open SpielmanGSWGeneral
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}
def walkPotential (b : Fin n → E) (v : E) (V : Finset (Fin n))
    (z : Vec n) (old : Option (Fin n)) : ℝ :=
  if h : (alive z).Nonempty then
    let p := picked (alive z) h old
    potential (energy (diffSpan b (phaseSet (alive z) V old)) v)
      (energy (diffSpan b ((alive z).erase p)) v) (z p)
  else 0

lemma walkPotential_nonneg (b : Fin n → E) (v : E) (V : Finset (Fin n))
    (z : Vec n) (old : Option (Fin n)) (hz : bounded z) (hV : alive z⊆V) :
    0≤walkPotential b v V z old := by
  unfold walkPotential
  split
  next h =>
    exact potential_nonneg (energy_nonneg _ _) (energy_mono (diffSpan_mono b
      ((Finset.erase_subset _ _).trans (alive_subset_phase _ _ _ hV))) _) (hz _)
  next h => norm_num

lemma walkPotential_le_phase (b : Fin n → E) (v : E) (V : Finset (Fin n))
    (z : Vec n) (old : Option (Fin n)) (hV : alive z⊆V) :
    walkPotential b v V z old ≤ energy (diffSpan b (phaseSet (alive z) V old)) v := by
  unfold walkPotential
  split
  next h =>
    exact potential_le_phase (energy_mono (diffSpan_mono b
      ((Finset.erase_subset _ _).trans (alive_subset_phase _ _ _ hV))) _)
  next h => exact energy_nonneg _ _

/-- After the pivot remains alive, only nonpivot span shrinks, hence the
potential weakly decreases relative to the old span at updated pivot value.
If pivot freezes, the next phase's live span lies inside the old nonpivot
span, and the old phase's updated potential is precisely its energy. -/
lemma childPotential_le (b : Fin n → E) (v : E) (V : Finset (Fin n))
    (z z' : Vec n) (p : Fin n) (hsub : alive z'⊆alive z)
    (hz' : bounded z') :
    walkPotential b v V z' (some p) ≤
      potential (energy (diffSpan b V) v) (energy (diffSpan b ((alive z).erase p)) v) (z' p)
    := by
  by_cases hp : p∈alive z'
  · rw [walkPotential,dif_pos ⟨p,hp⟩]
    simp only [picked,hp,if_pos,phaseSet]
    exact potential_shrink_nonpivot (energy_mono (diffSpan_mono b
      (Finset.erase_subset_erase _ hsub)) _)
  · have hf : |z' p|=1 := le_antisymm (hz' p) (not_mem_alive.mp hp)
    rw [potential_pivot_frozen hf]
    have hsub' : alive z'⊆(alive z).erase p := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun he=>hp (he ▸ hi),hsub hi⟩
    have he : energy (diffSpan b (alive z')) v ≤ energy (diffSpan b ((alive z).erase p)) v :=
      energy_mono (diffSpan_mono _ hsub') _
    by_cases hn : (alive z').Nonempty
    · rw [walkPotential,dif_pos hn]
      simp only [phaseSet,hp,if_false]
      exact (potential_le_phase (energy_mono (diffSpan_mono b (Finset.erase_subset _ _)) _)).trans he
    · rw [walkPotential,dif_neg hn]
      exact energy_nonneg _ _

theorem expect_sq_le_potential (b : Fin n → E) (K : ℝ) (hK : 0≤K)
    (hb : ∀ i j, i≠j→‖b i-b j‖^2≤K) (v : E) (center : ℝ)
    (k : ℕ) (z : Vec n) (old : Option (Fin n)) (V : Finset (Fin n))
    (hz : bounded z) (hc : integerCount z) (hV : alive z⊆V) :
    expect b (fun z => (obs b v z-center)^2) k z old ≤
      (obs b v z-center)^2+K*walkPotential b v V z old := by
  induction k generalizing z old V with
  | zero =>
    exact le_add_of_nonneg_right (mul_nonneg hK (walkPotential_nonneg b v V z old hz hV))
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · let p := picked (alive z) h old
      let hp := picked_mem (alive z) h old
      let S := phaseSet (alive z) V old
      let α := stepProb b z p hp
      let a := stepPlus b z p hp
      let c := stepMinus b z p hp
      let u := stepDirection b z p hp
      let zp := childPlus b z p hp
      let zm := childMinus b z p hp
      let Z := energy (diffSpan b S) v
      let W := energy (diffSpan b ((alive z).erase p)) v
      have hS : alive z⊆S := alive_subset_phase _ _ _ hV
      have hzP : bounded zp := childPlus_bounded b z p hp hz
      have hzM : bounded zm := childMinus_bounded b z p hp hz
      have hsubP : alive zp⊆alive z := childPlus_subset b z p hp
      have hsubM : alive zm⊆alive z := childMinus_subset b z p hp
      have hα : 0≤α ∧ α≤1 := stepProb_bounds b z p hp
      have hpP : walkPotential b v S zp (some p) ≤ potential Z W (z p+a) := by
        have hP := childPotential_le b v S z zp p hsubP hzP
        change walkPotential b v S zp (some p) ≤ potential Z W (zp p) at hP
        have he : zp p=z p+a := by
          unfold zp childPlus update
          rw [step_pivot,mul_one] <;> rfl
        rwa [he] at hP
      have hpM : walkPotential b v S zm (some p) ≤ potential Z W (z p-c) := by
        have hM := childPotential_le b v S z zm p hsubM hzM
        change walkPotential b v S zm (some p) ≤ potential Z W (zm p) at hM
        have he : zm p=z p-c := by
          unfold zm childMinus update
          rw [step_pivot,mul_one] <;> rfl
        rwa [he] at hM
      have hoP : obs b v zp=obs b v z+a*obs b v u := obs_update _ _ _ _ _
      have hoM : obs b v zm=obs b v z-c*obs b v u := by
        change obs b v (update z u (-c)) = _
        rw [obs_update]
        ring
      have hvu : (obs b v u)^2≤K*(Z-W) := step_direction_energy b z hz hc p hp S hS v K hb
      have hcent : α*a+(1-α)*(-c)=0 := step_centered b z p hp
      have hcoef : 0≤α*a^2+(1-α)*c^2 := add_nonneg
        (mul_nonneg hα.1 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hα.2) (sq_nonneg _))
      rw [expect_unfold b _ k z old h]
      change α*expect b (fun z=> (obs b v z-center)^2) k zp (some p) +
        (1-α)*expect b (fun z=> (obs b v z-center)^2) k zm (some p) ≤
        (obs b v z-center)^2+K*walkPotential b v V z old
      rw [walkPotential,dif_pos h]
      change _ ≤ (obs b v z-center)^2+K*potential Z W (z p)
      calc
        _ ≤ α*((obs b v zp-center)^2+K*walkPotential b v S zp (some p)) +
          (1-α)*((obs b v zm-center)^2+K*walkPotential b v S zm (some p)) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih zp (some p) S hzP (childPlus_integerCount b z p hp hz hc) (hsubP.trans hS)) hα.1)
              (mul_le_mul_of_nonneg_left (ih zm (some p) S hzM (childMinus_integerCount b z p hp hz hc) (hsubM.trans hS)) (sub_nonneg.mpr hα.2))
        _ ≤ α*((obs b v zp-center)^2+K*potential Z W (z p+a)) +
          (1-α)*((obs b v zm-center)^2+K*potential Z W (z p-c)) :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpP hK)) hα.1)
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpM hK)) (sub_nonneg.mpr hα.2))
        _ = (obs b v z-center)^2+(α*a^2+(1-α)*c^2)*(obs b v u)^2+
          K*(α*potential Z W (z p+a)+(1-α)*potential Z W (z p-c)) := by
            rw [hoP,hoM]
            linear_combination step_sq_identity (obs b v z-center) (obs b v u) a c α hcent
        _ ≤ (obs b v z-center)^2+(α*a^2+(1-α)*c^2)*(K*(Z-W))+
          K*(α*potential Z W (z p+a)+(1-α)*potential Z W (z p-c)) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvu hcoef)) le_rfl
        _ = _ := by
          have hh := potential_step_identity Z W (z p) a (-c) α hcent
          rw [neg_sq,← sub_eq_add_neg] at hh
          linear_combination K*hh
    · simp [expect,h,walkPotential]


/-- Actual balanced finite GSW law starting at any bounded fractional state
    with an integral expected treated count. The true zero-sum constrained
    minimization is used at every move, and the contrast variance bound
    depends only on the squared diameter K of the input columns. -/
theorem actual_balanced_covariance (b : Fin n→E) (K : ℝ) (hK : 0≤K)
    (hb : ∀ i j, i≠j→‖b i-b j‖^2≤K)
    (v : E) (z : Vec n) (hz : bounded z) (hc : integerCount z) :
    expect b (fun w=>(obs b v w-obs b v z)^2) n z none≤
      K*energy (diffSpan b (alive z)) v := by
  have he := expect_sq_le_potential b K hK hb v (obs b v z) n z none (alive z) hz hc (Subset.refl _)
  have hpot := walkPotential_le_phase b v (alive z) z none (Subset.refl _)
  rw [sub_self,zero_pow (by norm_num),zero_add] at he
  exact he.trans (mul_le_mul_of_nonneg_left hpot hK)

theorem actual_balanced_covariance_norm (b : Fin n→E) (K : ℝ) (hK : 0≤K)
    (hb : ∀ i j, i≠j→‖b i-b j‖^2≤K)
    (v : E) (z : Vec n) (hz : bounded z) (hc : integerCount z) :
    expect b (fun w=>(obs b v w-obs b v z)^2) n z none≤K*‖v‖^2 :=
  (actual_balanced_covariance b K hK hb v z hz hc).trans
    (mul_le_mul_of_nonneg_left (energy_le_norm _ _) hK)

end
end SpielmanGSWBalanced
#print axioms SpielmanGSWBalanced.actual_balanced_covariance
#print axioms SpielmanGSWBalanced.actual_balanced_covariance_norm
