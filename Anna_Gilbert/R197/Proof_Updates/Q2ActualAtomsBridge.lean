import Q2ActualLegal
import Q2CenterPrincipal
import Q2Centers
namespace GilbertQ2ActualAtomsBridge
open GilbertQ2JointReplay GilbertQ2PriorityOrigins GilbertQ2RankClipping GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2ThresholdDictionary GilbertQ2TraceDictionary GilbertQ2LongDictionary
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets Q2Centers
set_option autoImplicit false
set_option maxHeartbeats 4000000

def permMotion (p:Perm) (M:Motion) : Nat→Fin 3→Int := fun t i=>M t (oldSlot p i)

theorem schedule_stay (p:Perm) (M:Motion) (t len:Nat) (i:Fin 3) :
    scheduled (permMotion p M) t i len=stay M (oldSlot p i) t (t+len) := by
  induction len generalizing t with
  | zero=>simp [scheduled,stay_zero]
  | succ len ih=>
    have h:=ih (t+1)
    have hp:=stay_extend M (oldSlot p i) t t
    have ht:stay M (oldSlot p i) t (t+1)=M t (oldSlot p i):=by rw [hp,stay_zero];omega
    simp only [scheduled,permMotion]
    rw [h,show t+(len+1)=t+1+len by omega]
    unfold stay at *
    omega

theorem actual_intervals (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (M:Motion) (T:Nat) (A:List Int)
    (h:DictionaryOK ops init M T A) : hasIntervals A (permMotion p M) T := by
  intro t i len hlen
  rw [schedule_stay]
  exact h.stay _ _ _ (by omega) hlen

theorem cap_atom (ops:Nat→Q2TraceBuild.Op) (init:State) (M:Motion) (T:Nat) (A:List Int)
    (h:DictionaryOK ops init M T A) (t:Nat) (ht:t<T) (i:Fin 3) (w:Int) (hop:ops t=.upper i w) : w∈A := by
  have hm:Origin.born w∈origins (ops t) (false,i):=by rw [hop];simp [origins,ordinaryArcs,freshArcs]
  exact h.origin t ht _ _ hm

theorem converted_cap (p:Perm) (o:Q2TraceBuild.Op) (w:Int)
    (h:GilbertQ2JointThreshold.capValue (convert (permOp p o))=some w) : ∃ i,o=.upper i w := by
  cases o with
  | idle=>simp [permOp,convert,GilbertQ2JointThreshold.capValue] at h
  | upper i v=>
    by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;>
      simp [permOp,convert,GilbertQ2JointThreshold.capValue,ha,hb] at h <;> exact ⟨i,by simp [h]⟩
  | lower i v=>by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;> simp [permOp,convert,GilbertQ2JointThreshold.capValue,ha,hb] at h
  | keep i v=>by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;> simp [permOp,convert,GilbertQ2JointThreshold.capValue,ha,hb] at h
  | remove i q k io=>by_cases ha:newSlot p i=0 <;> by_cases hb:newSlot p i=1 <;> simp [permOp,convert,GilbertQ2JointThreshold.capValue,ha,hb] at h

theorem actual_cap_alphabet (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (M:Motion) (T:Nat) (A:List Int)
    (h:DictionaryOK ops init M T A) (t len:Nat) (ht:t+len≤T) : capAlphabet A (permSegment p ops t len) := by
  induction len generalizing t with
  | zero=>trivial
  | succ len ih=>
    refine ⟨?_,ih (t+1) (by omega)⟩
    intro w hw
    obtain ⟨i,hi⟩:=converted_cap p (ops t) w hw
    exact cap_atom ops init M T A h t (by omega) i w hi

theorem actual_nominal (p:Perm) (o:Q2TraceBuild.Op) :
    if GilbertQ2JointThreshold.dropCContinuation (convert (permOp p o)) then True
    else motion o p.c=nominalC (convert (permOp p o)) := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases fin3 a with rfl|rfl|rfl <;> rcases fin3 b with rfl|rfl|rfl <;> rcases fin3 c with rfl|rfl|rfl <;> try contradiction
  all_goals cases o with
  | idle=>trivial
  | upper i w=>rcases fin3 i with rfl|rfl|rfl <;> trivial
  | lower i w=>rcases fin3 i with rfl|rfl|rfl <;> trivial
  | keep i w=>rcases fin3 i with rfl|rfl|rfl <;> trivial
  | remove i q k io=>cases io <;> rcases fin3 i with rfl|rfl|rfl <;> trivial

theorem actual_nominal_match (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (M:Motion) (T:Nat) (A:List Int)
    (h:DictionaryOK ops init M T A) (t len:Nat) (ht:t+len≤T) : nominalMatch (permMotion p M) t (permSegment p ops t len) := by
  induction len generalizing t with
  | zero=>trivial
  | succ len ih=>
    refine ⟨?_,ih (t+1) (by omega)⟩
    have hp:=actual_nominal p (ops t)
    change (if GilbertQ2JointThreshold.dropCContinuation (convert (permOp p (ops t))) then True else M t p.c=nominalC (convert (permOp p (ops t))))
    rw [h.compatible t (by omega) p.c]
    exact hp

theorem rep_bridge (A:List Int) (n:Nat) (x:Int) (h:Rep A n x) : WordRep A n x := by
  obtain ⟨l,hl,hm,hs⟩:=h
  exact ⟨l,hl,hs,hm⟩

#print axioms actual_intervals
#print axioms actual_cap_alphabet
#print axioms actual_nominal_match
#print axioms rep_bridge
end GilbertQ2ActualAtomsBridge
