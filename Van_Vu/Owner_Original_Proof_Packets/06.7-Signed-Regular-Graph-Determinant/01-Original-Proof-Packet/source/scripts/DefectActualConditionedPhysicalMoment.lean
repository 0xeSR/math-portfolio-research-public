import scripts.DefectActualAlternatePhaseBridge
import scripts.DefectGeometryConditionedBand
/-! Exact move between the unnormalized uniform finite graph/proposal
moments used by the spectral estimates and the geometry-conditioned
reversible switch law of the determinant ODE. No TV-to-derivative step. -/
noncomputable section
open scoped Classical BigOperators
open Vu.DefectActualClippedChartGuards Vu.DefectActualRegularSwitchLaw Vu.DefectActualDeletedPairComparison
 Vu.DefectGeometryConditionedBand Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualConditionedPhysicalMoment
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def fraction {A:Type*} [Fintype A] (p:A→Prop):ℂ:=(Fintype.card {s // p s}:ℂ)/(Fintype.card A:ℂ)
theorem normalized {A:Type*} [Fintype A] (p:A→Prop) (f:A→ℂ):
    masked p f=fraction p*goodExpect p f:=by
  classical
  unfold masked fraction goodExpect
  rw [div_mul_eq_mul_div, Fintype.card_mul_expect,Fintype.expect_eq_sum_div_card]
  congr 1
  let u:=fun s:A=>if p s then f s else 0
  have h:=Fintype.sum_subtype_add_sum_subtype p u
  have h₁:(∑s:{s//p s},u s.val)=∑s:{s//p s},f s.val:=Finset.sum_congr rfl (fun s _=>if_pos s.property)
  have h₂:(∑s:{s//¬p s},u s.val)=0:=Finset.sum_eq_zero (fun s _=>if_neg s.property)
  rw [h₁,h₂,add_zero] at h;exact h.symm
theorem equal_mass (p:Graph N d→Prop) (hN:0<N) (hd:0<d):
   fraction (fun s:Proposal N d=>p (graphOf s))=fraction p:=by
  unfold fraction;change (Fintype.card (GoodProposal p):ℂ)/_ = _
  rw [goodProposal_card,proposal_card];push_cast
  have hn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have hdn:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  exact mul_div_mul_right _ _ (pow_ne_zero 2 (mul_ne_zero hn hdn))
theorem actual (p:Graph N d→Prop) (q:Proposal N d→Prop) (hqp:∀s,q s→p (graphOf s))
  (hN:0<N) (hd:0<d) (F:Proposal N d→ℂ) (X:Proposal N d→ℝ) (f:ℝ→ℂ) (h0:f 0=0):
  masked (guard q) (fun s=>F s*f (X (rawFlip s)-X s))=
    fraction p*(𝔼 s:GoodProposal p,F s.val*f (X ((goodSwitchEquiv p q s).val)-X s.val)):=by
  let Δ:=fun s:Proposal N d=>X (restrictedFlip rawFlip (fun u=>p (graphOf u) ∧ q u) s)-X s
  have h(g:Proposal N d): (if guard q g then F g*f (X (rawFlip g)-X g) else 0)=
    (if p (graphOf g) then F g*f (Δ g) else 0):=by
    by_cases ha:Admissible g
    · by_cases hq:q g ∧ q (rawFlip g)
      · have hp:=hqp g hq.1;have hp':=hqp (rawFlip g) hq.2
        simp [Vu.DefectActualDeletedPairComparison.guard,ha,hq.1,hq.2,hp,hp',Δ,restrictedFlip]
      · have hh:¬((p (graphOf g) ∧ q g) ∧ p (graphOf (rawFlip g)) ∧ q (rawFlip g)):=fun a=>hq ⟨a.1.2,a.2.2⟩
        simp [Vu.DefectActualDeletedPairComparison.guard,ha,hq,Δ,restrictedFlip,hh,h0]
    · have hr:rawFlip g=g:=by simp [rawFlip,ha]
      simp [Vu.DefectActualDeletedPairComparison.guard,ha,Δ,restrictedFlip,hr,h0]
  calc
    _=masked (fun s=>p (graphOf s)) (fun s=>F s*f (Δ s)):=Finset.expect_congr rfl (fun s _=>h s)
    _=fraction p*(𝔼 s:GoodProposal p,F s.val*f (X ((goodSwitchEquiv p q s).val)-X s.val)):=by rw [normalized,equal_mass p hN hd];rfl
#print axioms normalized
#print axioms equal_mass
#print axioms actual
end Vu.DefectActualConditionedPhysicalMoment
