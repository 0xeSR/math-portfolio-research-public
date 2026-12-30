import LPSourceRank
import LPGenericUnique
import LPNormalization
namespace LPLine
open Set Finset MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

/-- Exact n-smallest rule, all tie resolutions allowed. -/
def isSelection (d:Data I J) (z:V I) (S:Finset (Index I J)) : Prop :=
  S.card=Fintype.card I ∧ ∀ i∈S,∀j∉S,slack d.1 d.2.1 i z≤slack d.1 d.2.1 j z

/-- The primal/dual optima are represented by feasible zero-gap certificates.
A set of selected indices records the complement of U and the entirety of V. -/
def sourceLosses (d:Data I J) : Set ℝ≥0∞ := {t | ∃ x y z S, cert d x y ∧ z∈feasible d.1 d.2.1 ∧
  isSelection d z S ∧ S≠trueSet x y ∧ t=ENNReal.ofReal (dot d.2.2 x-dot d.2.2 z)}

def sourceDelta (d:Data I J) : ℝ≥0∞ := sInf (sourceLosses d)

theorem delta_characterization (d:Data I J) (t:ℝ≥0∞) :
    t≤sourceDelta d ↔ ∀ (x:V I) (y:V J) (z:V I) (S:Finset (Index I J)), cert d x y → z∈feasible d.1 d.2.1 →
      isSelection d z S → ENNReal.ofReal (dot d.2.2 x-dot d.2.2 z)<t → S=trueSet x y := by
  constructor
  · intro ht x y z S hcert hz hS hgap
    by_contra hne
    exact (not_le_of_gt hgap) (ht.trans (sInf_le ⟨x,y,z,S,hcert,hz,hS,hne,rfl⟩))
  · intro hs
    apply le_sInf
    rintro s ⟨x,y,z,S,hcert,hz,hS,hne,rfl⟩
    exact le_of_not_gt fun hgt=>hne (hs x y z S hcert hz hS hgt)

theorem delta_top_noCert {d:Data I J} (hn:¬∃x y,cert d x y) : sourceDelta d=⊤ := by
  unfold sourceDelta
  rw [show sourceLosses d=∅ from Set.eq_empty_iff_forall_notMem.mpr (by
    rintro t ⟨x,y,z,S,hc,_⟩; exact hn ⟨x,y,hc⟩),sInf_empty]

theorem good_delta (d:Data I J) (hn:d∉nonunique) (hr:d∉rankEx ∪ transposeData ⁻¹' rankEx) :
    orderDelta d ≤ sourceDelta d := by
  apply le_sInf
  rintro _ ⟨x,y,z,S,hc,hz,hSel,hNe,rfl⟩
  apply sInf_le
  obtain ⟨he,_,hcard⟩ := generic_counts hr hc
  have hcard' : S.card=(trueSet x y).card := hSel.1.trans (true_card hcard).symm
  obtain ⟨i,hi,hiS⟩ : ∃ i∈trueSet x y,i∉S := by
    by_contra! hsub
    exact hNe (Finset.eq_of_subset_of_card_le hsub hcard'.le).symm
  obtain ⟨j,hj,hjT⟩ : ∃ j∈S,j∉trueSet x y := by
    by_contra! hsub
    exact hNe (Finset.eq_of_subset_of_card_le hsub hcard'.ge)
  have hx := cert_opt hc
  have hu : uniqueOpt (feasible d.1 d.2.1) (dot d.2.2) x := by
    refine ⟨hx,?_⟩
    intro w hw hwv
    by_contra hne
    apply hn
    exact (mem_valEvent _ _).mpr ⟨dot d.2.2 x,⟨⟨x,hx.1,rfl⟩,hx.2⟩,w,x,⟨hw,hwv⟩,⟨hx.1,rfl⟩,hne⟩
  exact ⟨x,z,hu,hz,⟨i,j,(true_iff hc he i).mp hi,lt_of_le_of_ne (hc.1 j) (fun h=>hjT ((true_iff hc he j).mpr h.symm)),
    hSel.2 j hj i hiS⟩,rfl⟩

def sourceEvent (ε:ℝ) : Set (Data I J) :=
  {d | ∃ x y,cert d x y ∧ sourceDelta d≤ENNReal.ofReal (ε/sourceFactor d x y)}

/-- Literal normalized source classifier and distribution. The count is polynomial in the
dimensions, and the dependence on ε is square-root. The matrix law can be arbitrary. -/
theorem source_half_power (μ:Measure (AMat I J)) [IsProbabilityMeasure μ] (v:ℝ≥0) (hv:v≠0)
    (b₀:V J) (c₀:V I) {ε:ℝ} (hε:0<ε) :
    independentLaw μ v b₀ c₀ (sourceEvent ε) ≤ (Fintype.card (Index I J):ℝ≥0∞) *
      (densityCap v * ENNReal.ofReal (2*Real.sqrt (2*(ε*(dimFactor I J)^2))) +
       densityCap v * ENNReal.ofReal (4*Real.sqrt (2*(ε*(dimFactor I J)^2))) +
       densityCap v * ENNReal.ofReal (4*Real.sqrt (2*(ε*(dimFactor I J)^2)))) := by
  let E : Set (Data I J) := nonunique ∪ (rankEx ∪ transposeData ⁻¹' rankEx)
  let a := ε*(dimFactor I J)^2
  have ha : 0<a := by dsimp [a,dimFactor]; positivity
  have haE : independentLaw μ v b₀ c₀ E=0 :=
    measure_union_null (nonunique_null μ v hv b₀ c₀) (rankEx_null μ v hv b₀ c₀)
  let T := {d:Data I J | orderDelta d≤ENNReal.ofReal (a/(scale d.1)^2)}
  have hsub : sourceEvent ε⊆T∪E := by
    rintro d ⟨x,y,hc,hth⟩
    by_cases hd : d∈E
    · exact Or.inr hd
    · apply Or.inl
      exact (good_delta _ (fun h=>hd (Or.inl h)) (fun h=>hd (Or.inr h))).trans (hth.trans (ENNReal.ofReal_le_ofReal (factor_dom d x y ε hε)))
  apply (measure_mono hsub).trans
  apply (measure_union_le T E).trans
  rw [haE,add_zero]
  exact normalized_order_tail μ v hv b₀ c₀ ha

#print axioms delta_characterization
#print axioms source_half_power
end
end LPLine
