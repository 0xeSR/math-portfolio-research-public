import Q2CenterFinite
namespace GilbertQ2ThresholdDictionary
open GilbertQ2JointReplay GilbertQ2JointThreshold GilbertQ2JointExpiry GilbertQ2Repair GilbertQ2TraceDictionary GilbertQ2LongDictionary
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- Nominal C motion is independent of whether a slide is retained.
   This is fixed by the physical schedule. A prefix prior to deleting
   C and with B continuing has no dropped slide of any kind. -/
def nominalC : Op→Int
  | .keepA w | .keepB w | .dropA w | .dropB w=>w
  | _=>0

def nominalMatch (S:Nat→Slot→Int) (t:Nat) : List Op→Prop
  | []=>True
  | o::ops=>(if dropCContinuation o then True else S t 2=nominalC o)∧nominalMatch S (t+1) ops

def capAlphabet (A:List Int) : List Op→Prop
  | []=>True
  | o::ops=>(∀ w,capValue o=some w→w∈A)∧capAlphabet A ops

theorem bOrdinary_prefix (pre post:List Op) (h:bOrdinaryRun (pre++post)) : bOrdinaryRun pre := by
  induction pre with
  | nil=>trivial
  | cons o t ih=>exact ⟨h.1,ih h.2⟩

theorem nominal_prefix (S:Nat→Slot→Int) (t:Nat) (pre post:List Op)
    (h:nominalMatch S t (pre++post)) : nominalMatch S t pre := by
  induction pre generalizing t with
  | nil=>trivial
  | cons o ops ih=>exact ⟨h.1,ih (t+1) h.2⟩

theorem cap_in_alphabet (A:List Int) (pre post:List Op) (o:Op) (v:Int)
    (h:capAlphabet A (pre++o::post)) (hv:capValue o=some v) : v∈A := by
  induction pre with
  | nil=>exact h.1 v hv
  | cons o t ih=>exact ih h.2

theorem exact_nominal_motion (S:Nat→Slot→Int) (t:Nat) (pre:List Op)
    (h:bOrdinaryRun pre) (hd:noDropsC pre) (hn:nominalMatch S t pre) :
    motionSum pre=scheduled S t 2 pre.length := by
  induction pre generalizing t with
  | nil=>rfl
  | cons o ops ih=>
    have hx:moveC o=nominalC o:=by
      have hb:=h.1
      have hc:=hd.1
      cases o <;> simp [bOrdinaryAllowed,dropCContinuation,moveC,nominalC] at *
    have ht:=ih (t+1) h.2 hd.2 hn.2
    simp only [motionSum,List.length_cons,scheduled]
    have he:S t 2=nominalC o:=by simpa [hd.1] using hn.1
    rw [hx,←he,ht]

theorem actual_threshold_simple (S:Nat→Slot→Int) (A:List Int) (T t:Nat) (ops:List Op)
    (w u:Int) (hI:hasIntervals A S T) (hT:t+ops.length≤T) (hw:w∈A)
    (ho:bOrdinaryRun ops) (hn:nominalMatch S t ops) (hc:capAlphabet A ops)
    (hu:u=w∨u∈criticalCaps 0 ops) : WordRep A 2 u := by
  rcases hu with he|he
  · subst u; exact rep_weaken A 1 2 w (rep_single A w hw) (by decide)
  · obtain ⟨pre,post,o,v,heq,hd,hcap,hval⟩:=criticalCaps_description 0 ops u he
    rw [heq] at ho hn hc hT
    have hpre:=bOrdinary_prefix pre (o::post) ho
    have hnom:=nominal_prefix S t pre (o::post) hn
    have hmotion:=exact_nominal_motion S t pre hpre hd hnom
    have hv:=cap_in_alphabet A pre post o v hc hcap
    have hlen:t+pre.length≤T:=by simp at hT;omega
    have hi:=hI t 2 pre.length hlen
    have hu':u=v+scheduled S t 2 pre.length:=by omega
    rw [hu']
    exact rep_add A 1 1 _ _ (rep_single A _ hv) (rep_single A _ hi)

#print axioms exact_nominal_motion
#print axioms actual_threshold_simple
end GilbertQ2ThresholdDictionary
