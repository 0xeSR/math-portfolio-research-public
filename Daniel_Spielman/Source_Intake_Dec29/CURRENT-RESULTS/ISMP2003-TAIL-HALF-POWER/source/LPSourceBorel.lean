import LPGaussianEndpoint
namespace LPLine
open Set Finset MeasureTheory
open scoped NNReal ENNReal
noncomputable section

theorem sc_open {X:Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] {s:Set X} (h:IsOpen s) : IsSigmaCompact s := by
  haveI := h.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

theorem sc_closed {X:Type*} [TopologicalSpace X] [SigmaCompactSpace X] {s:Set X} (h:IsClosed s) : IsSigmaCompact s :=
  isSigmaCompact_iff_sigmaCompactSpace.mpr h.sigmaCompactSpace

theorem sc_inter {X:Type*} [TopologicalSpace X] [T2Space X] {s t:Set X} (hs:IsSigmaCompact s) (ht:IsSigmaCompact t) :
    IsSigmaCompact (s∩t) := by
  obtain ⟨K,hK,hcov⟩ := hs
  obtain ⟨B,hB,bcov⟩ := ht
  rw [←hcov,←bcov,iUnion_inter]
  apply isSigmaCompact_iUnion;intro n
  rw [inter_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun m=>(hK n).inter_right (hB m).isClosed)

theorem sc_proj {D X:Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    [TopologicalSpace X] [T2Space D] {s:Set (D×X)} (hs:IsSigmaCompact s) :
    MeasurableSet (Prod.fst '' s) := by
  obtain ⟨K,hK,he⟩ := hs.image_of_continuousOn continuous_fst.continuousOn
  rw [←he]; exact MeasurableSet.iUnion fun n=>(hK n).isClosed.measurableSet

variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]
abbrev WC (I J:Type*) := V I×V J×V I
abbrev DW (I J:Type*) := Data I J × WC I J
theorem cert_closed : IsClosed {p:Data I J×(V I×V J) | cert p.1 p.2.1 p.2.2} := by
  have hdf : IsClosed {p:Data I J×(V I×V J) | dualFeasible p.1 p.2.2} := by
    unfold dualFeasible
    rw [Set.setOf_and,Set.setOf_forall,Set.setOf_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun j=> isClosed_le continuous_const (by fun_prop)
    · apply isClosed_iInter;intro i
      apply isClosed_le continuous_const
      unfold dualSlack dot tr;fun_prop
  exact (FS_closed.preimage (show Continuous (fun p:Data I J×(V I×V J)=>(p.1,p.2.1)) by fun_prop)).inter
    (hdf.inter (isClosed_eq (show Continuous (fun p:Data I J×(V I×V J)=> dot p.1.2.2 p.2.1) by unfold dot;fun_prop)
      (show Continuous (fun p:Data I J×(V I×V J)=>dot p.1.2.1 p.2.2) by unfold dot;fun_prop)))

def wrongAt (S:Finset (Index I J)) (k:Index I J) : Set (DW I J) := if k∈S then
  {p|k∉trueSet p.2.1 p.2.2.1} else {p|k∈trueSet p.2.1 p.2.2.1}

theorem wrongAt_sc (S:Finset (Index I J)) (k:Index I J) : IsSigmaCompact (wrongAt S k) := by
  cases k with
  | inl i =>
    by_cases h : Sum.inl i∈S
    · simpa [wrongAt,h,trueSet,positives] using sc_open (isOpen_lt continuous_const (show Continuous (fun p:DW I J=>p.2.1 i) by fun_prop) : IsOpen {p:DW I J| 0<p.2.1 i})
    · simpa [wrongAt,h,trueSet,positives] using sc_closed (isClosed_le (show Continuous (fun p:DW I J=>p.2.1 i) by fun_prop) continuous_const : IsClosed {p:DW I J|p.2.1 i≤0})
  | inr j =>
    by_cases h : Sum.inr j∈S
    · simpa [wrongAt,h,trueSet,positives] using sc_closed (isClosed_le (show Continuous (fun p:DW I J=>p.2.2.1 j) by fun_prop) continuous_const : IsClosed {p:DW I J|p.2.2.1 j≤0})
    · simpa [wrongAt,h,trueSet,positives] using sc_open (isOpen_lt continuous_const (show Continuous (fun p:DW I J=>p.2.2.1 j) by fun_prop) : IsOpen {p:DW I J|0<p.2.2.1 j})

theorem wrong_sc (S:Finset (Index I J)) : IsSigmaCompact {p:DW I J| S≠trueSet p.2.1 p.2.2.1} := by
  rw [show {p:DW I J|S≠trueSet p.2.1 p.2.2.1}=⋃ k,wrongAt S k by
    ext p; simp only [Set.mem_setOf_eq,mem_iUnion]
    constructor
    · intro hn
      by_contra! h0
      apply hn
      ext k;by_cases h:k∈S <;> simpa [wrongAt,h] using h0 k
    · rintro ⟨k,hk⟩ he
      by_cases h:k∈S <;> simp [wrongAt,h,←he] at hk]
  exact isSigmaCompact_iUnion _ (wrongAt_sc S)

theorem selection_closed (S:Finset (Index I J)) : IsClosed {p: DW I J|isSelection p.1 p.2.2.2 S} := by
  by_cases hc:S.card=Fintype.card I
  · simp only [isSelection,hc,true_and,Set.setOf_forall]
    apply isClosed_iInter;intro i; apply isClosed_iInter;intro hi
    apply isClosed_iInter;intro j;apply isClosed_iInter;intro hj
    have h (k:Index I J) : Continuous (fun p:DW I J=>slack p.1.1 p.1.2.1 k p.2.2.2) :=
      (sl_cont k).comp (show Continuous (fun p:DW I J=>(p.1,p.2.2.2)) by fun_prop)
    exact isClosed_le (h i) (h j)
  · simp [isSelection,hc]

def sourceWitness (S:Finset (Index I J)) (a:ℝ≥0∞) : Set (DW I J) := {p | cert p.1 p.2.1 p.2.2.1 ∧
  p.2.2.2∈feasible p.1.1 p.1.2.1 ∧ isSelection p.1 p.2.2.2 S ∧ S≠trueSet p.2.1 p.2.2.1 ∧
  ENNReal.ofReal (dot p.1.2.2 p.2.1-dot p.1.2.2 p.2.2.2)<a}

theorem sourceWitness_sc (S:Finset (Index I J)) (a:ℝ≥0∞) : IsSigmaCompact (sourceWitness S a) := by
  have hc := cert_closed.preimage (show Continuous (fun p:DW I J=>(p.1,p.2.1,p.2.2.1)) by fun_prop)
  have hf := FS_closed.preimage (show Continuous (fun p:DW I J=>(p.1,p.2.2.2)) by fun_prop)
  have hg : Continuous (fun p:DW I J=>ENNReal.ofReal (dot p.1.2.2 p.2.1-dot p.1.2.2 p.2.2.2)) := by
    apply ENNReal.continuous_ofReal.comp; unfold dot; fun_prop
  exact sc_inter (sc_closed hc) (sc_inter (sc_closed hf) (sc_inter (sc_closed (selection_closed S))
    (sc_inter (wrong_sc S) (sc_open (isOpen_lt hg continuous_const)))))

theorem sourceDelta_measurable : Measurable (sourceDelta (I:=I) (J:=J)) := by
  apply measurable_of_Iio;intro a
  rw [show sourceDelta ⁻¹' Iio a = ⋃ S:Finset (Index I J),Prod.fst '' sourceWitness S a by
    ext d
    simp only [Set.mem_preimage,Set.mem_Iio,sourceDelta,sInf_lt_iff,mem_iUnion]
    constructor
    · rintro ⟨t,⟨x,y,z,S,hc,hz,hS,hne,rfl⟩,hgap⟩
      exact ⟨S,⟨d,x,y,z⟩,⟨hc,hz,hS,hne,hgap⟩,rfl⟩
    · rintro ⟨S,⟨d,x,y,z⟩,⟨hc,hz,hS,hne,hgap⟩,rfl⟩
      exact ⟨_,⟨x,y,z,S,hc,hz,hS,hne,rfl⟩,hgap⟩]
  exact MeasurableSet.iUnion fun S=>sc_proj (sourceWitness_sc S a)

#print axioms sourceDelta_measurable
end
end LPLine
