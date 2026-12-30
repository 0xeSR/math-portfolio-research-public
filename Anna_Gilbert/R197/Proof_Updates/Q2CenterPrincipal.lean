import Q2ThresholdDictionary
namespace GilbertQ2CenterPrincipal
open GilbertQ2JointReplay GilbertQ2JointThreshold GilbertQ2JointExpiry GilbertQ2ActualExpansion GilbertQ2ActualExtrema GilbertQ2PriorityOrigins GilbertQ2ExtremalReplay GilbertQ2PriorityRecurrence GilbertQ2JointPrincipal GilbertQ2CenterFinite GilbertQ2ThresholdDictionary GilbertQ2Repair GilbertQ2TraceDictionary GilbertQ2LongDictionary
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- Actual mixed common center dictionary membership. The finite start
   layer is explicit, and the threshold is generated from actual
   continuation operations, not supplied as a finite numeric oracle. -/
theorem mixed_center_principal (atoms:List Int) (labels:List Nat)
    (layers:Nat→List P) (weight:Nat→Int) (label:Nat)
    (S:Nat→Slot→Int) (T t:Nat) (K A B H v:Int) (ops:List Op)
    (finish:P→Prop) (reaches:∀ p,p∈layers label→legalRun K p ops→finish (run K p ops))
    (hlbl:label∈labels) (hz:0∈atoms) (hwatom:weight label∈atoms)
    (hI:hasIntervals atoms S T) (hT:t+ops.length≤T)
    (hnom:nominalMatch S t ops) (hcap:capAlphabet atoms ops)
    (hp:joint A B (weight label) H∈layers label)
    (hAB:B≤A) (hBw:weight label<B) (hw:0<weight label) (hH:0≤H) (hHw:H≤weight label) (hv:0<v)
    (hweights:weightsOK ops) (hord:bOrdinaryRun ops) (hl:legalRun K (joint A B (weight label) H) ops)
    (hj:jointDistanceRun K (joint A B (weight label) H) ops)
    (hswitch:(run K (joint A B (weight label) H) ops).db+v≤(run K (joint A B (weight label) H) ops).da ∨
      (run K (joint A B (weight label) H) ops).db+v≤(run K (joint A B (weight label) H) ops).dc)
    (hmax:Maximal (run K (joint A B (weight label) H) ops) finish)
    (hnegative:0<(run K (joint A B (weight label) H) ops).rb)
    (hpriorityD:(rankRun K (rankE (joint A B (weight label) H) initial) ops).db.fresh=false)
    (hpriorityS:(rankRun K (rankE (joint A B (weight label) H) initial) ops).rb.fresh=false)
    (simple:WordRep atoms 50 A∨WordRep atoms 50 B∨WordRep atoms 50 (A+B)) :
    A+B∈centers (words atoms 50) labels (extremum layers weight) := by
  rcases simple with ha|hb|hs
  · obtain ⟨u,hHu,_,hdesc,hupper,hlower⟩:=joint_extremal_principal K A B (weight label) H v ops
      (fun p=>p∈layers label) finish reaches hAB hBw hw hH hHw hv hweights hord hl hj hswitch hmax hnegative hpriorityD hpriorityS
    have hu:=actual_threshold_simple S atoms T t ops (weight label) u hI hT hwatom hord hnom hcap hdesc
    exact actual_center_dictionary atoms labels layers weight label A B H u hlbl hz hp hHu
      (rep_weaken _ 2 50 _ hu (by decide)) (Or.inl ha) hupper hlower
  · obtain ⟨u,hHu,_,hdesc,hupper,hlower⟩:=joint_extremal_principal K A B (weight label) H v ops
      (fun p=>p∈layers label) finish reaches hAB hBw hw hH hHw hv hweights hord hl hj hswitch hmax hnegative hpriorityD hpriorityS
    have hu:=actual_threshold_simple S atoms T t ops (weight label) u hI hT hwatom hord hnom hcap hdesc
    exact actual_center_dictionary atoms labels layers weight label A B H u hlbl hz hp hHu
      (rep_weaken _ 2 50 _ hu (by decide)) (Or.inr hb) hupper hlower
  · exact center_simple_mem _ _ _ _ (rep_mem_words atoms _ 50 hz hs)

#print axioms mixed_center_principal
end GilbertQ2CenterPrincipal
