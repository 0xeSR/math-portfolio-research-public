import ACSKPaddedGram
import ACSKTracked
import ACSKAdmissible
import ACSK3Asymptotic
namespace ACSKGraph
open ACSK Finset Filter
noncomputable section
local instance (p:Prop) : Decidable p := Classical.propDecidable p

/-- Eliminate all padding vertices by the full SM2.1 column step. Restrict to
the surviving core (the exact graph is given by 'leaf_core_after_all'), run the
two sorted stars followed by j and exact minimum-degree elimination until one
label remains, then extend the surviving columns by zero on deleted labels. -/
def sourceRun {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) :=
  bindL (runLeaves k (univ:Finset (Fin (padding N q k))).toList ⟨padInput hN M D,[]⟩) (fun s=>
    mapL (trackedLaw hN M D) (fun t=>t.columns.map embedCol ++ s.columns))

theorem sourceRun_eq {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ) :
    sourceRun hN M D = mapL (trackedLaw hN M D)
      (fun t=>finalCols (P:=padding N q k) (hub hN) t.columns) := by
  rw [sourceRun,padInput,allLeaves]
  simp [bindL,pureL,finalCols]

theorem finite_source_failure {N q k:ℕ} (hN:q+4*k<N) (M:ℝ) (hM:0<M) (D:ℕ)
    (hk:3≤k) (hq:q≤k) (hNM:(N:ℝ)*M≤weak k) (C:ℝ) (hC:C<(q:ℝ)/13) :
  prefixBound k q ≤ prob (sourceRun hN M D) (fun cs=>¬relativeGuarantee (padInput hN M D) cs C) := by
  rw [sourceRun_eq,prob_map]
  have hgood : good (trackedLaw hN M D) := good_bind _ (prefix3_good hN M D (by omega)) _
    (fun s _=>minFinish_good _ _ _ _ _)
  apply (tracked_witness hN M hM D hk hq hNM).trans
  apply prob_mono _ hgood
  intro s _ hw
  exact padded_failure _ _ _ _ _ (witness_refutes hN M hM D (by omega) s.1 hw C hC)

/-- No fixed condition bound has polynomially small failure probability for
every admissible sorted-neighbor AC-skmk run on every weighted simple input.
The only assumptions are the ordinary upper and lower asymptotic bounds on
the chosen positive split schedule and the desired tail constants. -/
theorem high_k_source_counterexample (sched:ℕ→ℕ) (a B C δ W:ℝ) (ha:0<a)(hB:0<B)(hδ:0<δ)(hW:0<W)
    (hlo:∀ᶠ m:ℕ in atTop,a*(Real.log (m:ℝ))^2≤(sched m:ℝ))
    (hhi:∀ᶠ m:ℕ in atTop,(sched m:ℝ)≤B*(Real.log (m:ℝ))^2):
    ∃ q:ℕ, 0<q ∧ ∀ᶠ N:ℕ in atTop,
      let k:=sched (N^2)
      ∃ hN:q+4*k<N,
      let M:=weak k/(N:ℝ)
      let D:=N/4
      (padSupp hN D).Connected ∧ (padSupp hN D).edgeFinset.card=N^2 ∧
      LegalPrefix hN M D ∧ 0<M ∧ (∀ x y, if (padSupp hN D).Adj x y then 0<(padInput hN M D).weight x y ∧ (padInput hN M D).count x y=k
                       else (padInput hN M D).weight x y=0 ∧ (padInput hN M D).count x y=0) ∧
      W/((N:ℝ)^2)^δ < prob (sourceRun hN M D) (fun cs=>¬relativeGuarantee (padInput hN M D) cs C) := by
  obtain ⟨q,hq,hqC,he⟩:=ACSK3Asymptotic.eventual_parameters sched a B C δ W ha hB hδ hW hlo hhi
  refine ⟨q,hq,?_⟩
  filter_upwards [he] with N hn
  let k:=sched (N^2)
  obtain ⟨h2,hk,hbig,hf⟩:=hn
  change 2*q<k at h2;change 3≤k at hk;change 100*k<N at hbig
  have hN:q+4*k<N := by omega
  have hNr:0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hkr:0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hw:0<weak k := by unfold weak;positivity
  let M:=weak k/(N:ℝ)
  have hM:0<M:=div_pos hw hNr
  have hNM:(N:ℝ)*M≤weak k := by dsimp [M];field_simp;exact le_rfl
  refine ⟨hN,padded_connected hN (N/4) (by omega) (by omega),padded_card hN _ (by omega),legalPrefixProof hN M hM hk h2 hbig,hM,?_,?_⟩
  · intro x y;exact padInputSpec hN M hM _ (by omega) x y
  · exact hf.trans_le (finite_source_failure hN M hM (N/4) hk (by omega) hNM C hqC)

#check high_k_source_counterexample
#print axioms high_k_source_counterexample
#print axioms coreMinThree
#print axioms allLeaves
#print axioms minAt_spec
end
end ACSKGraph
