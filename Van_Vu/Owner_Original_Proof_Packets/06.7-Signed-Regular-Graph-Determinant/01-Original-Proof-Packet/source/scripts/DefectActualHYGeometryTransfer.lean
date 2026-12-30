import scripts.DefectActualBicyclicFlux
import LocalLaw.StrongBadCenterProbability
/-! The source local law conditions on both ball excess and a non-tree
center count. The determinant proof uses only the former, to retain
the sharp geometry flux. This supplies the actual finite-probability
and arbitrary-polynomial count transfer (not the source local law itself). -/
noncomputable section
open Filter LocalLaw
open scoped BigOperators Classical
namespace Vu.DefectActualHYGeometryTransfer
variable {N d : ℕ}
def Ω (R : ℕ) (g : LocalLaw.RegularGraph N d) :=∀ o,graphBallExcess g.graph o R≤1
abbrev mass (P : LocalLaw.RegularGraph N d→Prop):=eventMass LocalLaw.RegularGraph.weight P

theorem mass_le_one [Nonempty (LocalLaw.RegularGraph N d)] (P : LocalLaw.RegularGraph N d→Prop) :
    mass P≤1 := by
  calc
    _≤∑ g : LocalLaw.RegularGraph N d,LocalLaw.RegularGraph.weight g:= by
      apply Finset.sum_le_sum
      intro g _
      by_cases h : P g <;> simp [h,LocalLaw.RegularGraph.weight_nonnegative]
    _=1:=LocalLaw.RegularGraph.weight_normalized

theorem mass_nonneg (P : LocalLaw.RegularGraph N d→Prop) : 0 ≤ mass P :=
  Finset.sum_nonneg (fun g _=>by split <;> first | exact LocalLaw.RegularGraph.weight_nonnegative _ | rfl)

theorem actual_transfer (R ω : ℕ) (c D : ℝ) (hω : 1≤ω)
    [Nonempty (LocalLaw.RegularGraph N d)] (P : LocalLaw.RegularGraph N d→Prop) (hD : 0≤D)
    (hcount : mass (fun g : LocalLaw.RegularGraph N d=>Ω R g ∧
      (N:ℝ)^c<((nonTreeCenters g.graph R).card:ℝ))≤D)
    (hsource : mass (fun g : LocalLaw.RegularGraph N d=>g.structural R ω ⌊(N:ℝ)^c⌋₊ ∧ ¬P g)/
      mass (fun g : LocalLaw.RegularGraph N d=>g.structural R ω ⌊(N:ℝ)^c⌋₊)≤D) :
    mass (fun g : LocalLaw.RegularGraph N d=>Ω R g ∧ ¬P g)≤2*D := by
  let S:=fun g : LocalLaw.RegularGraph N d=>g.structural R ω ⌊(N:ℝ)^c⌋₊
  let B:=fun g : LocalLaw.RegularGraph N d=>Ω R g ∧ (N:ℝ)^c<((nonTreeCenters g.graph R).card:ℝ)
  have hsb : mass (fun g=>S g ∧ ¬P g)≤D := by
    by_cases hs : 0 < mass S
    · have hh:mass (fun g=>S g ∧ ¬P g)≤D*mass S:=(div_le_iff₀ hs).mp hsource
      exact hh.trans ((mul_le_mul_of_nonneg_left (mass_le_one S) hD).trans_eq (mul_one _))
    · have hs' : mass S=0:=le_antisymm (le_of_not_gt hs) (mass_nonneg _)
      exact (eventMass_mono _ LocalLaw.RegularGraph.weight_nonnegative (fun g hg=>hg.1)).trans
        (hs'.le.trans hD)
  have hi : mass (fun g : LocalLaw.RegularGraph N d=>Ω R g ∧ ¬P g)≤
      mass (fun g=>B g ∨ S g ∧ ¬P g) := by
    apply eventMass_mono _ LocalLaw.RegularGraph.weight_nonnegative
    rintro g ⟨hg,hp⟩
    by_cases h : (N:ℝ)^c<((nonTreeCenters g.graph R).card:ℝ)
    · exact Or.inl ⟨hg,h⟩
    · exact Or.inr ⟨⟨fun o=>(hg o).trans hω,Nat.le_floor (le_of_not_gt h)⟩,hp⟩
  exact (hi.trans (eventMass_union_le _ LocalLaw.RegularGraph.weight_nonnegative _ _)).trans
    ((add_le_add hcount hsb).trans_eq (by ring))

theorem eventual_transfer (d D ω : ℕ) (c : ℝ) (hd : 3≤d) (hω : 1≤ω) (hc : 0<c)
    (P : (N:ℕ)→LocalLaw.RegularGraph N d→Prop)
    (hs : ∀ᶠ N : ℕ in atTop,Nonempty (LocalLaw.RegularGraph N d)→
      let R:=logarithmicRadius (c/4) d N
      mass (fun g : LocalLaw.RegularGraph N d=>g.structural R ω ⌊(N:ℝ)^c⌋₊ ∧ ¬P N g)/
      mass (fun g : LocalLaw.RegularGraph N d=>g.structural R ω ⌊(N:ℝ)^c⌋₊)≤1/(N:ℝ)^D) :
    ∀ᶠ N : ℕ in atTop,Nonempty (LocalLaw.RegularGraph N d)→
      mass (fun g : LocalLaw.RegularGraph N d=>Ω (logarithmicRadius (c/4) d N) g ∧ ¬P N g)≤
        2/(N:ℝ)^D := by
  filter_upwards [hs,eventually_strong_badCenter_probability d 1 D c c hd hc.le (by linarith)] with N hs hcount
  intro hg
  letI:=hg
  exact (actual_transfer _ ω c _ hω (P N) (by positivity) hcount (hs hg)).trans_eq (by ring)
#print axioms actual_transfer
#print axioms eventual_transfer
end Vu.DefectActualHYGeometryTransfer
