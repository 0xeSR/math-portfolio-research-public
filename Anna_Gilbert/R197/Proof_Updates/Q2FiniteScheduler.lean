import Q2ProgramWeights
import Q2GeneratedTableCount
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Q2FiniteScheduler
open Q2ProgramWeights Q2GlobalProgram Q2RawProgram Q2LegChoices Q2ReachTable Q2Offsets Q2TraceBuild

def base (c : Nat) : Nat := 9*c
def pending (c f : Nat) : Nat := 9*c+f+1
def flagAt (i : Nat) : Flags := allFlags.getD i (flagOf false false false)

def stageAt (ss : List Stage) (t : Nat) : Option Stage := ss.reverse[t/6]?
def codeAt (K : Int) (io : Bool) (s : Stage) (f phase : Nat) : Op :=
  (s.code K io (flagAt f)).getD phase .idle

def branchLabel (s : Stage) (c f phase : Nat) : Nat :=
  if phase=0 then base c else if phase=6 then base (c+flagsCost s.legs (flagAt f)) else
    pending (c+flagsCost s.legs (flagAt f)) f

def branchIds (budget : Nat) : List (Nat×Nat) :=
  (List.range (budget+1)).flatMap fun c=>(List.range 8).map fun f=>(c,f)

def stageChoices (K : Int) (io : Bool) (s : Stage) (budget phase l m : Nat) : List Op :=
  (branchIds budget).filterMap fun (c,f)=>
    if c+flagsCost s.legs (flagAt f)≤budget ∧ l=branchLabel s c f phase ∧ m=branchLabel s c f (phase+1)
    then some (codeAt K io s f phase) else none

def schedule (K : Int) (io : Bool) (ss : List Stage) (budget : Nat) : Schedule where
  labels := fun _=>List.range (9*(budget+1))
  initLabel := fun l=>decide (l=base 0)
  choices := fun t l m=>
    match stageAt ss t with
    | none=>[]
    | some s=>stageChoices K io s budget (t%6) l m

def allOps (K : Int) (io : Bool) (ss : List Stage) (t : Nat) : List Op :=
  match stageAt ss t with
  | none=>[]
  | some s=>(List.range 8).map fun f=>codeAt K io s f (t%6)

def caps (K : Int) (io : Bool) (ss : List Stage) (t : Nat) : List Int :=
  (allOps K io ss t).filterMap fun o=>match o with | .upper _ w=>some w | _=>none

def nominal (ss : List Stage) : Motion := fun t i=>
  match stageAt ss t with
  | none=>0
  | some s=>match s.drop with
    | none=>0
    | some d=>if t%6=0 ∧ i≠(dropPerm d).c then (s.legs d).getD 0 else 0

theorem stage_len (K : Int) (io : Bool) (s : Stage) (b : Flags) : (s.code K io b).length=6 := by
  cases hd:s.drop <;> simp [Stage.code,hd,raw_star_length,raw_slide_length]

theorem getD_mem_of_lt {α : Type} (L : List α) (n : Nat) (a : α) (h : n<L.length) :
    L.getD n a∈L := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem stageAt_mem (ss : List Stage) (t : Nat) (s : Stage) (h : stageAt ss t=some s) : s∈ss := by
  unfold stageAt at h
  obtain ⟨hi,he⟩:=List.getElem?_eq_some_iff.mp h
  apply List.mem_reverse.mp
  rw [←he]
  exact List.getElem_mem hi

theorem choices_spec (K : Int) (io : Bool) (s : Stage) (budget phase l m : Nat) (o : Op) :
    o∈stageChoices K io s budget phase l m ↔
      ∃ c f,c≤budget ∧ f<8 ∧ c+flagsCost s.legs (flagAt f)≤budget ∧ l=branchLabel s c f phase ∧
        m=branchLabel s c f (phase+1) ∧ o=codeAt K io s f phase := by
  unfold stageChoices
  constructor
  · intro h
    obtain ⟨⟨c,f⟩,hm,he⟩:=List.mem_filterMap.mp h
    have hcf:c≤budget∧f<8 := by
      unfold branchIds at hm
      obtain ⟨c',hc',hm⟩:=List.mem_flatMap.mp hm
      obtain ⟨f',hf',he'⟩:=List.mem_map.mp hm
      have h:=List.mem_range.mp hc'
      have h' :=List.mem_range.mp hf'
      simp at he'
      omega
    dsimp at he
    split at he
    · rename_i hh
      exact ⟨c,f,hcf.1,hcf.2,hh.1,hh.2.1,hh.2.2,(Option.some.inj he).symm⟩
    · contradiction
  · rintro ⟨c,f,hc,hf,hcost,hl,hm,rfl⟩
    apply List.mem_filterMap.mpr
    refine ⟨(c,f),?_,?_⟩
    · unfold branchIds
      exact List.mem_flatMap.mpr ⟨c,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨f,List.mem_range.mpr hf,rfl⟩⟩
    · simp [hcost,hl,hm]

theorem choices_subset (K : Int) (io : Bool) (ss : List Stage) (budget t l m : Nat) (o : Op)
    (h : o∈(schedule K io ss budget).choices t l m) : o∈allOps K io ss t := by
  unfold schedule allOps at *
  cases he:stageAt ss t with
  | none=>simp [he] at h
  | some s=>
    simp only [he] at h ⊢
    obtain ⟨c,f,hc,hf,_,_,_,rfl⟩:=(choices_spec K io s budget (t%6) l m o).mp h
    exact List.mem_map.mpr ⟨f,List.mem_range.mpr hf,rfl⟩

theorem allOps_bound (K : Int) (io : Bool) (ss : List Stage) (t : Nat) :
    (allOps K io ss t).length≤8 := by
  unfold allOps
  cases stageAt ss t <;> simp

theorem caps_bound (K : Int) (io : Bool) (ss : List Stage) (t : Nat) :
    (caps K io ss t).length≤8 :=
  Nat.le_trans (List.length_filterMap_le _ _) (allOps_bound K io ss t)

theorem label_bound (K : Int) (io : Bool) (ss : List Stage) (budget t : Nat) :
    ((schedule K io ss budget).labels t).length=9*(budget+1) := by simp [schedule]

theorem cap_complete (K : Int) (io : Bool) (ss : List Stage) (t : Nat) (i : Fin 3) (w : Int)
    (h : Op.upper i w∈allOps K io ss t) : w∈caps K io ss t := by
  exact List.mem_filterMap.mpr ⟨.upper i w,h,rfl⟩

theorem allOps_valid (K B : Int) (io : Bool) (ss : List Stage) (t : Nat) (o : Op)
    (h : o∈allOps K io ss t)
    (hw : ∀ s∈ss,∀ b:Flags,∀ a∈s.code K io b,goodRaw K B a) : goodRaw K B o := by
  unfold allOps at h
  cases he:stageAt ss t with
  | none=>simp [he] at h
  | some s=>
    simp only [he] at h
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp h
    exact hw s (stageAt_mem ss t s he) (flagAt f) _ (getD_mem_of_lt _ _ _ (by rw [stage_len];omega))

theorem allOps_motion (K : Int) (io : Bool) (ss : List Stage) (t : Nat) (o : Op)
    (h : o∈allOps K io ss t) : ∀ i,motion o i=nominal ss t i := by
  unfold allOps at h
  intro i
  unfold nominal
  cases he:stageAt ss t with
  | none=>simp [he] at h
  | some s=>
    simp only [he] at h
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp h
    cases hd:s.drop with
    | none=>
      simp only [codeAt,Stage.code,hd]
      apply raw_star_motion
      exact getD_mem_of_lt _ _ _ (by rw [raw_star_length];omega)
    | some d=>
      simp only [codeAt,Stage.code,hd]
      exact raw_slide_motion K d io s.legs (flagAt f) (t%6) i (by omega)

theorem concrete_table_count (K B : Int) (io : Bool) (ss : List Stage) (budget T l : Nat)
    (qs : List GilbertQ2JointReplay.P) (hK : 0<K) (hB : 0≤B)
    (hTotal : GilbertQ2GeneratedTableCount.boundSum (fun _=>2*B) T<K)
    (hW : ∀ s∈ss,∀ b:Flags,∀ a∈s.code K io b,goodRaw K B a)
    (hl : l∈(schedule K io ss budget).labels T)
    (hND : qs.Nodup)
    (hMax : ∀ q∈qs,maximal (reachable K (schedule K io ss budget) Q2RetainedActual.idPerm T l) q) :
    qs.length≤Q2UniformCount.countBound (2*(7+T*(8*24)+(T+1)*((T+1)*3))) (T*((9*(budget+1))*(6*8))) := by
  apply GilbertQ2GeneratedTableCount.generated_maximal_table_count K (nominal ss) T 8 (9*(budget+1)) 8
    (allOps K io ss) (schedule K io ss budget) (caps K io ss) (fun _=>2*B) l qs hK
    (fun t _=>allOps_bound K io ss t) (fun t _=>by rw [label_bound]; exact Nat.le_refl _) (fun t _=>caps_bound K io ss t)
    hl (fun _ _=>by omega) hTotal ?_ hND hMax
  intro k hk l m o ho
  have h:=choices_subset K io ss budget k l m o ho
  have hw:=allOps_valid K B io ss k o h hW
  refine ⟨h,fun i=>(allOps_motion K io ss k o h i).symm,?_,?_,?_,?_⟩
  · rw [Q2RetainedActual.amount_same]
    exact hw.1
  · rw [Q2RetainedActual.amount_same]
    exact hw.2.1
  · exact (Q2RetainedActual.reset_same K o).mpr hw.2.2.1
  · intro c w he
    exact ⟨hw.2.2.2.1 c w he,cap_complete K io ss k c w (he ▸ h)⟩

#print axioms concrete_table_count
#print axioms choices_spec
#print axioms choices_subset
#print axioms allOps_bound
#print axioms caps_bound
#print axioms label_bound
#print axioms allOps_valid
#print axioms allOps_motion
end Q2FiniteScheduler
