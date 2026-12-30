import SpielmanGSWFiniteLaw
open Finset Submodule
open scoped InnerProductSpace
namespace SpielmanGSWGeneral
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}

def walkPotential (b : Fin n → E) (v : E) (V : Finset (Fin n))
    (z : Vec n) (old : Option (Fin n)) : ℝ :=
  if h : (alive z).Nonempty then
    let p := picked (alive z) h old
    potential (energy (spanOf b (phaseSet (alive z) V old)) v)
      (energy (spanOf b ((alive z).erase p)) v) (z p)
  else 0

lemma walkPotential_nonneg (b : Fin n → E) (v : E) (V : Finset (Fin n))
    (z : Vec n) (old : Option (Fin n)) (hz : bounded z) (hV : alive z⊆V) :
    0≤walkPotential b v V z old := by
  unfold walkPotential
  split
  next h =>
    exact potential_nonneg (energy_nonneg _ _) (energy_mono (spanOf_mono b
      ((Finset.erase_subset _ _).trans (alive_subset_phase _ _ _ hV))) _) (hz _)
  next h => norm_num

lemma walkPotential_le_phase (b : Fin n → E) (v : E) (V : Finset (Fin n))
    (z : Vec n) (old : Option (Fin n)) (hV : alive z⊆V) :
    walkPotential b v V z old ≤ energy (spanOf b (phaseSet (alive z) V old)) v := by
  unfold walkPotential
  split
  next h =>
    exact potential_le_phase (energy_mono (spanOf_mono b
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
      potential (energy (spanOf b V) v) (energy (spanOf b ((alive z).erase p)) v) (z' p)
    := by
  by_cases hp : p∈alive z'
  · rw [walkPotential,dif_pos ⟨p,hp⟩]
    simp only [picked,hp,if_pos,phaseSet]
    exact potential_shrink_nonpivot (energy_mono (spanOf_mono b
      (Finset.erase_subset_erase _ hsub)) _)
  · have hf : |z' p|=1 := le_antisymm (hz' p) (not_mem_alive.mp hp)
    rw [potential_pivot_frozen hf]
    have hsub' : alive z'⊆(alive z).erase p := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun he=>hp (he ▸ hi),hsub hi⟩
    have he : energy (spanOf b (alive z')) v ≤ energy (spanOf b ((alive z).erase p)) v :=
      energy_mono (spanOf_mono _ hsub') _
    by_cases hn : (alive z').Nonempty
    · rw [walkPotential,dif_pos hn]
      simp only [phaseSet,hp,if_false]
      exact (potential_le_phase (energy_mono (spanOf_mono b (Finset.erase_subset _ _)) _)).trans he
    · rw [walkPotential,dif_neg hn]
      exact energy_nonneg _ _

def obs (b : Fin n → E) (v : E) (z : Vec n) : ℝ := ⟪disc b z,v⟫_ℝ

lemma obs_update (b : Fin n → E) (v : E) (z u : Vec n) (δ : ℝ) :
    obs b v (update z u δ)=obs b v z+δ*obs b v u := by
  unfold obs update
  rw [disc_add,disc_smul,inner_add_left,real_inner_smul_left]

theorem obs_mean (b : Fin n → E) (v : E) (k : ℕ) (z : Vec n) (old : Option (Fin n)) :
    expect b (obs b v) k z old=obs b v z := by
  induction k generalizing z old with
  | zero => rfl
  | succ k ih =>
    by_cases h : (alive z).Nonempty
    · rw [expect_unfold b _ k z old h]
      rw [ih,ih]
      let p := picked (alive z) h old
      let hp := picked_mem (alive z) h old
      change stepProb b z p hp * obs b v (update z (stepDirection b z p hp) (stepPlus b z p hp)) +
        (1-stepProb b z p hp)*obs b v (update z (stepDirection b z p hp) (-stepMinus b z p hp)) =
        obs b v z
      rw [obs_update,obs_update]
      linear_combination (obs b v (stepDirection b z p hp)) * step_centered b z p hp
    · simp [expect,h]

lemma step_sq_identity (x y a b p : ℝ) (h : p*a+(1-p)*(-b)=0) :
    p*(x+a*y)^2+(1-p)*(x-b*y)^2 = x^2+(p*a^2+(1-p)*b^2)*y^2 := by
  linear_combination (2*x*y)*h

theorem expect_sq_le_potential (b : Fin n → E) (hb : ∀ i, ‖b i‖≤1) (v : E)
    (k : ℕ) (z : Vec n) (old : Option (Fin n)) (V : Finset (Fin n))
    (hz : bounded z) (hV : alive z⊆V) :
    expect b (fun z => (obs b v z)^2) k z old ≤
      (obs b v z)^2+walkPotential b v V z old := by
  induction k generalizing z old V with
  | zero =>
    exact le_add_of_nonneg_right (walkPotential_nonneg b v V z old hz hV)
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
      let Z := energy (spanOf b S) v
      let W := energy (spanOf b ((alive z).erase p)) v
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
      have hvu : (obs b v u)^2≤Z-W := direction_discrepancy_bound b (alive z) p hp S hS v (hb p)
      have hcent : α*a+(1-α)*(-c)=0 := step_centered b z p hp
      have hcoef : 0≤α*a^2+(1-α)*c^2 := add_nonneg
        (mul_nonneg hα.1 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hα.2) (sq_nonneg _))
      rw [expect_unfold b _ k z old h]
      change α*expect b (fun z=> (obs b v z)^2) k zp (some p) +
        (1-α)*expect b (fun z=> (obs b v z)^2) k zm (some p) ≤
        (obs b v z)^2+walkPotential b v V z old
      rw [walkPotential,dif_pos h]
      change _ ≤ (obs b v z)^2+potential Z W (z p)
      calc
        _ ≤ α*((obs b v zp)^2+walkPotential b v S zp (some p)) +
          (1-α)*((obs b v zm)^2+walkPotential b v S zm (some p)) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih zp (some p) S hzP (hsubP.trans hS)) hα.1)
              (mul_le_mul_of_nonneg_left (ih zm (some p) S hzM (hsubM.trans hS)) (sub_nonneg.mpr hα.2))
        _ ≤ α*((obs b v zp)^2+potential Z W (z p+a)) +
          (1-α)*((obs b v zm)^2+potential Z W (z p-c)) :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpP) hα.1)
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpM) (sub_nonneg.mpr hα.2))
        _ = (obs b v z)^2+(α*a^2+(1-α)*c^2)*(obs b v u)^2+
          (α*potential Z W (z p+a)+(1-α)*potential Z W (z p-c)) := by
            rw [hoP,hoM]
            linear_combination step_sq_identity (obs b v z) (obs b v u) a c α hcent
        _ ≤ (obs b v z)^2+(α*a^2+(1-α)*c^2)*(Z-W)+
          (α*potential Z W (z p+a)+(1-α)*potential Z W (z p-c)) :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvu hcoef)) le_rfl
        _ = _ := by
          have hh := potential_step_identity Z W (z p) a (-c) α hcent
          rw [neg_sq,← sub_eq_add_neg] at hh
          linarith
    · simp [expect,h,walkPotential]

/-- Actual finite GSW law starting at zero, n exact maximal endpoint steps
suffice, and every linear discrepancy has second moment at most ‖v‖².
No concentration inequality is assumed. -/
theorem actual_gsw_covariance (b : Fin n → E) (hb : ∀ i, ‖b i‖≤1) (v : E) :
    expect b (fun z => (obs b v z)^2) n (fun _=>0) none ≤ ‖v‖^2 := by
  have hz : bounded (fun _ : Fin n => (0:ℝ)) := by intro i; norm_num
  have he := expect_sq_le_potential b hb v n (fun _=>0) none univ hz (Finset.subset_univ _)
  have hpot := walkPotential_le_phase b v univ (fun _=>0) none (Finset.subset_univ _)
  have henergy := energy_le_norm (spanOf b (phaseSet (alive (fun _=>0)) univ none)) v
  have hzobs : obs b v (fun _=>0)=0 := by simp [obs,disc_zero]
  rw [hzobs,zero_pow (by norm_num),zero_add] at he
  exact he.trans (hpot.trans henergy)

#print axioms expect_sq_le_potential
#print axioms actual_gsw_covariance
end
end SpielmanGSWGeneral
