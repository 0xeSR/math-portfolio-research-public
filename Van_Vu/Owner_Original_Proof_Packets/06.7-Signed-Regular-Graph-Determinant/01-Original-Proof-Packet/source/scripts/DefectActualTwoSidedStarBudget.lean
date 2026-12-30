import scripts.DefectActualCommonStarIntegral
import scripts.DefectActualBicyclicFluxLimit
/-! Common old/new event at the *same* graph size. The structural
crossing cost is exactly the one-direction flux, not the larger total
probability of structural failure. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarBoundaryFlux Vu.DefectActualBicyclicFlux
  Vu.DefectActualBicyclicFluxLimit Vu.DefectActualCommonStarScale Vu.DefectActualCommonStarGeometry
  Vu.DefectActualStarWitness Vu.DefectActualLocalStarScale Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualTwoSidedStarBudget
variable {N d j:ℕ}
def mass {A:Type*} [Fintype A] (p:A→Prop):ℝ:=𝔼 s:A,if p s then (1:ℝ) else 0
theorem invariant {A:Type*} [Fintype A] (e:Equiv.Perm A) (p:A→Prop):
    mass (fun s=>p (e s))=mass p:=by
  exact Fintype.expect_equiv e _ _ (fun _=>rfl)
theorem joint {A:Type*} [Fintype A] (e:Equiv.Perm A) (Ω P L:A→Prop):
    mass (fun s=>Ω s ∧ ¬((P s ∧ L s) ∧ (Ω (e s) ∧ P (e s) ∧ L (e s))))≤
      2*mass (fun s=>Ω s ∧ ¬P s)+2*mass (fun s=>¬L s)+mass (fun s=>Ω s ∧ ¬Ω (e s)):=by
  let p:=fun s=>Ω s ∧ ¬P s
  let l:=fun s=>¬L s
  let x:=fun s=>Ω s ∧ ¬Ω (e s)
  let ind:=fun b:Prop=>if b then (1:ℝ) else 0
  have pt(s:A):ind (Ω s ∧ ¬((P s ∧ L s) ∧ (Ω (e s) ∧ P (e s) ∧ L (e s))))≤
      ind (p s)+ind (l s)+ind (x s)+ind (p (e s))+ind (l (e s)):=by
    unfold ind p l x
    by_cases ho:Ω s <;> by_cases ho':Ω (e s) <;>
      by_cases hp:P s <;> by_cases hp':P (e s) <;> by_cases hl:L s <;> by_cases hl':L (e s)
        <;> simp only [*,not_true_eq_false,not_false_eq_true,and_self,and_true,true_and,and_false,false_and,if_true,if_false]
        <;> norm_num
  have hh:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>pt s)
  simp only [Finset.expect_add_distrib] at hh
  change _ ≤ mass p+mass l+mass x+mass (fun s=>p (e s))+mass (fun s=>l (e s)) at hh
  rw [invariant,invariant] at hh
  exact hh.trans_eq (by ring)

def localCoordinates (γ η:ℝ) (t:SamplingCoordinates N d j):Prop:=
    avoids t.1 (LocalLaw.nonTreeCenters t.1.val (radius d γ η+2)) t.2 ∧ far t.1 t.2 (4*radius d γ η+5)
def localOK (γ η:ℝ) (s:AcceptedSpace N d j):Prop:=localCoordinates γ η (actualChart N d j s)
theorem local_failure (γ η:ℝ):mass (fun s:AcceptedSpace N d j=>¬localOK γ η s)=bad N d j γ η:=by
  unfold mass;rw [chart_law_R];unfold bad
  apply Finset.expect_congr rfl;intro g _
  apply Finset.expect_congr rfl;intro t _
  have hx : localOK γ η ((actualChart N d j).symm ⟨g,t⟩) ↔ localCoordinates γ η ⟨g,t⟩:=by
    unfold localOK;rw [Equiv.apply_symm_apply]
  by_cases h:localCoordinates γ η (⟨g,t⟩:SamplingCoordinates N d j)
  · have hh:=hx.mpr h
    change avoids g _ t ∧ far g t _ at h
    simp only [if_neg (not_not_intro hh),if_pos h]
  · have hh:=fun x=>h (hx.mp x)
    change ¬(avoids g _ t ∧ far g t _) at h
    simp only [if_pos hh,if_neg h]
theorem actual_two_sided (R:ℕ) (γ η:ℝ) (P:RegularGraph N d→Prop) (q:Raw N d j→Prop):
    let Ω:=fun s:AcceptedSpace N d j=>good R (graphS s)
    let S:=fun s:AcceptedSpace N d j=>P (graphS s)
    let L:=localOK (N:=N) (d:=d) (j:=j) γ η
    let e:=starEquiv q
    mass (fun s=>Ω s ∧ ¬((S s ∧ L s) ∧ (Ω (e s) ∧ S (e s) ∧ L (e s))))≤
      2*mass (fun s=>Ω s ∧ ¬S s)+2*bad N d j γ η+flux N d j R q:=by
  dsimp only
  have hh:=joint (starEquiv q) (fun s=>good R (graphS s)) (fun s=>P (graphS s)) (localOK γ η)
  rw [local_failure] at hh
  have hflux : mass (fun s=>good R (graphS s) ∧ ¬good R (graphS (starEquiv q s)))=flux N d j R q:=by
    unfold mass flux
    apply Finset.expect_congr rfl;intro s _
    by_cases h:good R (graphS s) ∧ ¬good R (graphS (starEquiv q s)) <;> simp [h]
  rw [hflux] at hh;exact hh
#print axioms joint
#print axioms local_failure
#print axioms actual_two_sided
end Vu.DefectActualTwoSidedStarBudget
