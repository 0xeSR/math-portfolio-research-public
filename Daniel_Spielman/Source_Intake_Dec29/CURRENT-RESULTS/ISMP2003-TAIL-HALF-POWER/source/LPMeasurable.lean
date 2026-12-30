import LPActualLines
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Maps.Proper.Basic
namespace LPLine
open Set MeasureTheory
noncomputable section
open Classical

theorem exists_closed_measurable {D X : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] [MetricSpace X] [ProperSpace X] [Inhabited X]
    (S : Set (D×X)) (hS : IsClosed S) :
    MeasurableSet {d | ∃ x,(d,x)∈S} := by
  let K (n : ℕ) := Metric.closedBall (default:X) n
  have he : {d | ∃ x,(d,x)∈S}=⋃n:ℕ, {d | ∃ x∈K n,(d,x)∈S} := by
    ext d
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨n,hn⟩ := exists_nat_ge (dist x (default:X))
      exact ⟨n,x,hn,hx⟩
    · rintro ⟨n,x,hx,he⟩
      exact ⟨x,he⟩
  rw [he]; apply MeasurableSet.iUnion
  intro n
  haveI : CompactSpace (K n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : D×K n → D×X := fun p => (p.1,p.2.val)
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have he' : {d | ∃ x∈K n,(d,x)∈S}=Prod.fst '' (f ⁻¹' S) := by ext d; simp [f]
  rw [he']
  exact (isClosedMap_fst_of_compactSpace _ (hS.preimage hf)).measurableSet

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Data (I J : Type*) := AMat I J × V J × V I
abbrev DVal (I J : Type*) := Data I J × ℝ

def sl (k : Index I J) (z : Data I J × V I) := slack z.1.1 z.1.2.1 k z.2

def obj (z : Data I J × V I) := dot z.1.2.2 z.2

theorem sl_cont (k : Index I J) : Continuous (sl k) := by
  cases k <;> unfold sl slack dot <;> fun_prop

theorem obj_cont : Continuous (obj (I:=I) (J:=J)) := by unfold obj dot;fun_prop

def FS : Set (Data I J × V I) := {z|z.2∈feasible z.1.1 z.1.2.1}

theorem FS_closed : IsClosed (FS (I:=I) (J:=J)) := by
  change IsClosed {z | ∀ k,0≤sl k z}
  rw [show {z:Data I J × V I | ∀ k,0≤sl k z}=⋂k, {z|0≤sl k z} by ext;simp]
  exact isClosed_iInter fun k => isClosed_le continuous_const (sl_cont k)

def valGraph : Set (DVal I J) :=
  {z | (∃ x,x∈feasible z.1.1 z.1.2.1 ∧ dot z.1.2.2 x=z.2) ∧
      ∀ x∈feasible z.1.1 z.1.2.1,dot z.1.2.2 x≤z.2}

theorem attained_measurable : MeasurableSet {z : DVal I J | ∃ x,x∈feasible z.1.1 z.1.2.1 ∧ dot z.1.2.2 x=z.2} := by
  refine exists_closed_measurable {z:DVal I J×V I|z.2∈feasible z.1.1.1 z.1.1.2.1 ∧ dot z.1.1.2.2 z.2=z.1.2} ?_
  exact (FS_closed.preimage (show Continuous (fun z:DVal I J × V I=>(z.1.1,z.2)) by fun_prop)).inter
    (isClosed_eq (obj_cont.comp (show Continuous (fun z:DVal I J × V I=>(z.1.1,z.2)) by fun_prop)) (by fun_prop))

theorem improveSet_eq (z : DVal I J) :
    (∃ x ∈ feasible z.1.1 z.1.2.1,z.2<dot z.1.2.2 x) ↔
    ∃ n : ℕ, ∃ x ∈ feasible z.1.1 z.1.2.1,z.2+1/(n+1:ℕ)≤dot z.1.2.2 x := by
  constructor
  · rintro ⟨x,hx,hgt⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(dot z.1.2.2 x-z.2))
    have hpos : 0<dot z.1.2.2 x-z.2 := sub_pos.mpr hgt
    have hn' : 1<(n:ℝ)*(dot z.1.2.2 x-z.2) := (div_lt_iff₀ hpos).mp hn
    have hn'' : 0<(n:ℝ)+1 := by positivity
    refine ⟨n,x,hx,?_⟩
    push_cast
    have hh : 1/((n:ℝ)+1)≤dot z.1.2.2 x-z.2 := (div_le_iff₀ hn'').mpr (by nlinarith)
    linarith
  · rintro ⟨n,x,hx,hn⟩
    exact ⟨x,hx,by linarith [show 0<(1:ℝ)/(n+1:ℕ) by positivity]⟩

theorem valGraph_measurable : MeasurableSet (valGraph (I:=I) (J:=J)) := by
  have hm : MeasurableSet {z:DVal I J|∃ x∈feasible z.1.1 z.1.2.1,z.2<dot z.1.2.2 x} := by
    rw [show {z:DVal I J|∃ x∈feasible z.1.1 z.1.2.1,z.2<dot z.1.2.2 x}
      =⋃n:ℕ,{z:DVal I J|∃x∈feasible z.1.1 z.1.2.1,z.2+1/(n+1:ℕ)≤dot z.1.2.2 x} by
        ext z; simp [improveSet_eq z]]
    apply MeasurableSet.iUnion; intro n
    refine exists_closed_measurable {z:DVal I J×V I|z.2∈feasible z.1.1.1 z.1.1.2.1 ∧ z.1.2+1/(n+1:ℕ)≤dot z.1.1.2.2 z.2} ?_
    exact (FS_closed.preimage (show Continuous (fun z:DVal I J × V I=>(z.1.1,z.2)) by fun_prop)).inter
      (isClosed_le (by fun_prop) (obj_cont.comp (show Continuous (fun z:DVal I J × V I=>(z.1.1,z.2)) by fun_prop)))
  have he : valGraph (I:=I) (J:=J)={z|∃x,x∈feasible z.1.1 z.1.2.1∧dot z.1.2.2 x=z.2}∩
      {z:DVal I J|∃ x∈feasible z.1.1 z.1.2.1,z.2<dot z.1.2.2 x}ᶜ := by ext z; simp [valGraph,not_lt]
  rw [he]
  exact attained_measurable.inter hm.compl

theorem val_inj : InjOn Prod.fst (valGraph (I:=I) (J:=J)) := by
  intro a ha b hb he
  rcases a with ⟨d,t⟩
  rcases b with ⟨e,u⟩
  change d=e at he
  subst e
  apply congrArg (Prod.mk d)
  obtain ⟨⟨x,hx,he⟩,hmax⟩ := ha
  obtain ⟨⟨y,hy,hf⟩,hmay⟩ := hb
  have h1 := hmax y hy; have h2 := hmay x hx
  dsimp at he hf h1 h2
  linarith

def valEvent (E : Set (DVal I J)) : Set (Data I J) := Prod.fst '' (valGraph∩E)

theorem valEvent_measurable (E : Set (DVal I J)) (hE : MeasurableSet E) :
    MeasurableSet (valEvent E) :=
  (valGraph_measurable.inter hE).image_of_measurable_injOn measurable_fst (val_inj.mono inter_subset_left)

theorem mem_valEvent (E : Set (DVal I J)) (d : Data I J) :
    d∈valEvent E ↔ ∃ t,(d,t)∈valGraph ∧ (d,t)∈E := by simp [valEvent]

def atValue (z : DVal I J) (x : V I) := x∈feasible z.1.1 z.1.2.1 ∧ dot z.1.2.2 x=z.2

theorem atValue_closed : IsClosed {z:DVal I J×V I|atValue z.1 z.2} := by
  exact (FS_closed.preimage (show Continuous (fun z:DVal I J × V I=>(z.1.1,z.2)) by fun_prop)).inter
    (isClosed_eq (obj_cont.comp (show Continuous (fun z:DVal I J × V I=>(z.1.1,z.2)) by fun_prop)) (by fun_prop))

def nonuniqueV : Set (DVal I J) := {z | ∃ x y, atValue z x ∧ atValue z y ∧ x≠y}

theorem nonuniqueV_measurable : MeasurableSet (nonuniqueV (I:=I) (J:=J)) := by
  have hneq (x y : V I) : x≠y ↔ ∃ n : ℕ, (1:ℝ)/(n+1:ℕ)≤dist x y := by
    constructor
    · intro h
      have hp := dist_pos.mpr h
      obtain ⟨n,hn⟩ := exists_nat_gt (1/dist x y)
      have h1 := (div_lt_iff₀ hp).mp hn
      refine ⟨n,?_⟩; push_cast
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    · rintro ⟨n,hn⟩
      exact dist_pos.mp ((show 0<(1:ℝ)/(n+1:ℕ) by positivity).trans_le hn)
  rw [show nonuniqueV (I:=I) (J:=J) = ⋃ n:ℕ,{z | ∃ q:V I×V I,atValue z q.1∧atValue z q.2∧(1:ℝ)/(n+1:ℕ)≤dist q.1 q.2} by
    ext z; simp [nonuniqueV,hneq]; aesop]
  apply MeasurableSet.iUnion; intro n
  refine exists_closed_measurable {z:DVal I J×(V I×V I)|atValue z.1 z.2.1∧atValue z.1 z.2.2∧(1:ℝ)/(n+1:ℕ)≤dist z.2.1 z.2.2} ?_
  exact (atValue_closed.preimage (show Continuous (fun z:DVal I J × (V I×V I)=>(z.1,z.2.1)) by fun_prop)).inter
    ((atValue_closed.preimage (show Continuous (fun z:DVal I J × (V I×V I)=>(z.1,z.2.2)) by fun_prop)).inter
      (isClosed_le continuous_const (show Continuous (fun z:DVal I J × (V I×V I) => dist z.2.1 z.2.2) by fun_prop)))

def nonunique : Set (Data I J) := valEvent nonuniqueV
theorem nonunique_measurable : MeasurableSet (nonunique (I:=I) (J:=J)) := valEvent_measurable _ nonuniqueV_measurable

#print axioms valEvent_measurable
#print axioms nonunique_measurable
end
end LPLine
