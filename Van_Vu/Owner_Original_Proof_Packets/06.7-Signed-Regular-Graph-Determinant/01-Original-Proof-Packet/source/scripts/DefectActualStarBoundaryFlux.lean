import scripts.DefectActualStarWitness
/-! Actual graph probability flux for the same-size star permutation:
for O(R)-vertex edge-deletion certificates, changing a bad graph to good
costs the bad-graph probability * O(R/N), not the bad probability alone. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarWitness
open Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualStarBoundaryFlux
variable {N d j : ℕ}
def graphS (s : AcceptedSpace N d j) : RegularGraph N d:=⟨s.val.1,s.property.1⟩
def dest (g : RegularGraph N d) (t : Coordinates g j) (q : Raw N d j→Prop) :
    RegularGraph N d:=graphS (starEquiv q ((actualChart N d j).symm ⟨g,t⟩))

theorem chart_law_R (F : AcceptedSpace N d j→ℝ) :
    (𝔼 s,F s)=𝔼 g : RegularGraph N d,𝔼 t : Coordinates g j,
      F ((actualChart N d j).symm ⟨g,t⟩) := by
  apply Complex.ofReal_injective
  simpa only [Fintype.expect_eq_sum_div_card,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast] using exact_graph_mark_law (fun s=>(F s:ℂ))

theorem witness_indicator (g : RegularGraph N d) (S : Finset (Fin N)) (j : ℕ)
    (hN : 0<N) (hd : 0<d) :
    (𝔼 t : Coordinates g j,if avoids g S t then (0:ℝ) else 1)≤
      ((j+d*j:ℕ):ℝ)*(S.card:ℝ)/(N:ℝ) := by
  have hcard : Fintype.card (Coordinates g j)≠0 := by rw [coordinates_cardinality];positivity
  haveI : Nonempty (Coordinates g j) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
  have he : (𝔼 t : Coordinates g j,if avoids g S t then (1:ℝ) else 0)=
      (Fintype.card {t : Coordinates g j // avoids g S t}:ℝ)/(Fintype.card (Coordinates g j):ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_subtype (avoids g S),←Finset.sum_filter]
    simp
  have hc (t : Coordinates g j) : (if avoids g S t then (0:ℝ) else 1)=
      1-(if avoids g S t then 1 else 0) := by split <;> norm_num
  simp_rw [hc,Finset.expect_sub_distrib,Fintype.expect_const,he]
  exact witness_hit_probability g S j hN hd

theorem flux_reversal (p : RegularGraph N d→Prop) (q : Raw N d j→Prop) :
    (𝔼 s : AcceptedSpace N d j,if p (graphS s) ∧ ¬p (graphS (starEquiv q s)) then (1:ℝ) else 0)=
    (𝔼 s : AcceptedSpace N d j,if ¬p (graphS s) ∧ p (graphS (starEquiv q s)) then (1:ℝ) else 0) := by
  apply Fintype.expect_equiv (starEquiv q)
  intro s
  change (if p (graphS s) ∧ ¬p (graphS (starEquiv q s)) then _ else _) =
      (if ¬p (graphS (starEquiv q s)) ∧ p (graphS (starMove q (starMove q s))) then _ else _)
  simp only [starMove_involutive q s,and_comm]

theorem actual_star_flux (p : RegularGraph N d→Prop) (q : Raw N d j→Prop)
    (W : RegularGraph N d→Finset (Fin N)) (R : ℕ) (hN : 0<N) (hd : 0<d)
    (hsize : ∀ g,¬p g → (W g).card≤R)
    (hrepair : ∀ g (t : Coordinates g j), ¬p g → p (dest g t q) →
      ∃ v∈W g,∃ w∈W g,g.val.Adj v w ∧ ¬(dest g t q).val.Adj v w) :
    (𝔼 s : AcceptedSpace N d j,if p (graphS s) ∧ ¬p (graphS (starEquiv q s)) then (1:ℝ) else 0) ≤
      (((j+d*j:ℕ):ℝ)*(R:ℝ)/(N:ℝ))*(𝔼 g : RegularGraph N d,if ¬p g then (1:ℝ) else 0) := by
  rw [flux_reversal,chart_law_R,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro g _
  change (𝔼 t : Coordinates g j,if ¬p g ∧ p (dest g t q) then (1:ℝ) else 0)≤_
  by_cases hg : p g
  · simp [hg]
  · rw [if_pos hg,mul_one]
    have hrow (t : Coordinates g j) : (if ¬p g ∧ p (dest g t q) then (1:ℝ) else 0) ≤
        if avoids g (W g) t then 0 else 1 := by
      by_cases hit : p (dest g t q)
      · obtain ⟨v,hv,w,hw,hev,hn⟩:=hrepair g t hg hit
        have hb:=changed_chart_hits g t q (W g) v w hv hw hev hn
        simp [hg,hit,hb]
      · by_cases h : avoids g (W g) t <;> simp [hg,hit,h]
    calc
      _ ≤ 𝔼 t : Coordinates g j,if avoids g (W g) t then (0:ℝ) else 1 :=
        Finset.expect_le_expect (fun t _=>hrow t)
      _ ≤ _ := (witness_indicator g (W g) j hN hd).trans (by gcongr;exact_mod_cast hsize g hg)

#print axioms witness_indicator
#print axioms flux_reversal
#print axioms actual_star_flux
end Vu.DefectActualStarBoundaryFlux
