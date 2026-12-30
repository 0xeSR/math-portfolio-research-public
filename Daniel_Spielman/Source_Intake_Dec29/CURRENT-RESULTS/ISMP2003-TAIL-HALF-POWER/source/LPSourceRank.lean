import LPGenericRank
import LPCertificate
namespace LPLine
open Set Finset MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

def transposeData (d:Data I J) : Data J I := (tr d.1,d.2.2,d.2.1)
theorem transposeData_measurable : Measurable (transposeData (I:=I) (J:=J)) := by
  unfold transposeData tr;fun_prop

theorem dualRank_null (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) (U:Finset J) (W:Finset I) (hc:U.card<W.card) :
    independentLaw μ v b₀ c₀ (transposeData ⁻¹' rankEvent U W)=0 := by
  let E := transposeData ⁻¹' rankEvent U W
  have hm : MeasurableSet E := transposeData_measurable (rankEvent_measurable U W)
  apply le_antisymm _ (zero_le _)
  apply prod_uniform μ ((coordinateGaussian v b₀).prod (coordinateGaussian v c₀)) _ hm; intro A
  exact prod_uniform (coordinateGaussian v b₀) (coordinateGaussian v c₀) _ (measurable_prodMk_left hm) _ fun b=>
    (rank_section U W hc (tr A) c₀ b v hv).le

def rankEx : Set (Data I J) := ⋃ U:Finset I, ⋃ W:Finset J, if U.card<W.card then rankEvent U W else ∅

theorem rankEx_null (μ : Measure (AMat I J)) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : v≠0)
    (b₀ : V J) (c₀ : V I) : independentLaw μ v b₀ c₀ (rankEx ∪ transposeData ⁻¹' rankEx)=0 := by
  apply measure_union_null
  · apply measure_iUnion_null;intro U; apply measure_iUnion_null;intro W
    by_cases hc : U.card<W.card
    · simpa [hc] using rank_null μ v hv b₀ c₀ U W hc
    · simp [hc]
  · simp only [rankEx,preimage_iUnion]
    apply measure_iUnion_null;intro U; apply measure_iUnion_null;intro W
    by_cases hc : U.card<W.card
    · simpa [hc] using dualRank_null μ v hv b₀ c₀ U W hc
    · simp [hc]

theorem supportedSum {K:Type*} [Fintype K] [DecidableEq K] (a z:V K) (hz:∀i,0≤z i) :
    ∑ i:positives z,a i*z i=dot a z := by
  rw [Finset.sum_coe_sort (positives z) (fun i=>a i*z i)]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hn : ¬0<z i := by simpa [positives] using hi
  simp [le_antisymm (not_lt.mp hn) (hz i)]

theorem rows_le {d:Data I J} (hd:d∉rankEx) (U:Finset I) (W:Finset J) (hw:d∈rankEvent U W) : W.card≤U.card := by
  by_contra! hc
  apply hd
  exact mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨W,by simpa [hc] using hw⟩⟩

theorem generic_counts {d:Data I J} (hgood:d∉rankEx ∪ transposeData ⁻¹' rankEx)
    {x:V I} {y:V J} (h:cert d x y) :
    tightRows d x=positives y ∧ tightCols d y=positives x ∧ (positives x).card=(positives y).card := by
  apply cert_counts h
  · apply rows_le (fun hh=>hgood (Or.inl hh))
    refine ⟨fun i=>x i,?_⟩
    intro j
    have he : slack d.1 d.2.1 (Sum.inr (j:J)) x=0 := (Finset.mem_filter.mp j.property).2
    change d.2.1 j-dot (d.1 j) x=0 at he
    change d.2.1 j = ∑ i:positives x,d.1 j i*x i
    rw [supportedSum (d.1 j) x (fun i=>h.1 (Sum.inl i))]; linarith
  · apply rows_le (d:=transposeData d) (fun hh=>hgood (Or.inr hh))
    refine ⟨fun i=>y i,?_⟩
    intro i
    have he : dualSlack d y (i:I)=0 := (Finset.mem_filter.mp i.property).2
    change dot (tr d.1 i) y -d.2.2 i=0 at he
    change d.2.2 i = ∑ j:positives y,tr d.1 i j*y j
    rw [supportedSum (tr d.1 i) y h.2.1.1]; linarith

def trueSet (x:V I) (y:V J) : Finset (Index I J) := (positives x)ᶜ.disjSum (positives y)

theorem true_card {x:V I} {y:V J} (hc:(positives x).card=(positives y).card) :
    (trueSet x y).card = Fintype.card I := by
  rw [trueSet,card_disjSum,←hc]; exact Finset.card_compl_add_card _

theorem true_iff {d:Data I J} {x:V I} {y:V J} (h:cert d x y) (he:tightRows d x=positives y) (k:Index I J) :
    k∈trueSet x y ↔ slack d.1 d.2.1 k x=0 := by
  cases k with
  | inl i =>
    simp only [trueSet,inl_mem_disjSum,Finset.mem_compl,positives,Finset.mem_filter,Finset.mem_univ,true_and,not_lt,slack]
    exact ⟨fun hi=>le_antisymm hi (h.1 (Sum.inl i)),fun hi=>hi.le⟩
  | inr j => simp [trueSet,←he,tightRows]

#print axioms rankEx_null
#print axioms generic_counts
end
end LPLine
