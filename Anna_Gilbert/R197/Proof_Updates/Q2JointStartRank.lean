import Q2PermutationBridge
namespace GilbertQ2JointStartRank
open GilbertQ2JointReplay GilbertQ2ActualExpansion GilbertQ2ActualExtrema GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge GilbertQ2ActualTraceRank GilbertQ2PermutationBridge
open Q2TraceBuild Q2ChosenTrace
set_option autoImplicit false

/- At a cap step, the only fresh upper birth is the capped slot.
   Demand marks do not occur in a cap step. -/
theorem cap_other_old (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) (i c:Fin 3) (w:Int)
    (hop:ops t=.upper c w) (hi:i≠c) : (rows ops init (t+1) (false,i)).birth≤t := by
  have h:=chosen_spec (ops t) (rows ops init t) t (false,i)
  obtain ⟨o,ho,he⟩:=h.1
  rw [hop] at ho
  cases o with
  | born v=>simp [origins,ordinaryArcs,freshArcs,hi] at ho
  | mark j d=>simp [origins,ordinaryArcs,freshArcs,hi] at ho
  | ordinary j d=>
    obtain ⟨cnt,tr⟩:=selected_trace ops init t (false,j)
    have ht:=(trace_timestamp_bound tr).1
    change (chosen (ops t) (rows ops init t) t (false,i)).label.birth≤t
    rw [he]
    exact ht

theorem cap_demand_old (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) (i c:Fin 3) (w:Int)
    (hop:ops t=.upper c w) : (rows ops init (t+1) (true,i)).mark≤t := by
  have h:=chosen_spec (ops t) (rows ops init t) t (true,i)
  obtain ⟨o,ho,he⟩:=h.1
  rw [hop] at ho
  cases o with
  | born v=>simp [origins,ordinaryArcs,freshArcs] at ho
  | mark j d=>simp [origins,ordinaryArcs,freshArcs] at ho
  | ordinary j d=>
    obtain ⟨cnt,tr⟩:=selected_trace ops init t (true,j)
    have ht:=(trace_timestamp_bound tr).2
    change (chosen (ops t) (rows ops init t) t (true,i)).label.mark≤t
    rw [he]
    exact ht

theorem cap_attained_fresh (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) (c:Fin 3) (w:Int)
    (hop:ops t=.upper c w) (hv:(rows ops init (t+1) (false,c)).value=w) :
    (rows ops init (t+1) (false,c)).birth=t+1 := by
  have h:=chosen_spec (ops t) (rows ops init t) t (false,c)
  have hb:Origin.born w∈origins (ops t) (false,c):=by rw [hop];simp [origins,ordinaryArcs,freshArcs]
  have hbest:=cand_label (h.2 (.born w) hb)
  have hh:=distance_labels ops init (t+1) (false,c) rfl
  change (rows ops init (t+1) (false,c)).prefer (makeBirth (false,c) w (t+1)) at hbest
  have hp:=trace_timestamp_bound (Classical.choose_spec (selected_trace ops init (t+1) (false,c)))
  simp [Label.prefer,makeBirth,hv,hh] at hbest
  omega

theorem exact_joint_start_rank (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) (A B w H:Int)
    (hop:ops t=.upper p.c w) (hK:A+w<K) (hw:0<w) (hAB:B≤A) (hBw:w<B)
    (hda:(rows ops init (t+1) (false,p.a)).value=A)
    (hdb:(rows ops init (t+1) (false,p.b)).value=A+w)
    (hdc:(rows ops init (t+1) (false,p.c)).value=w)
    (hra:(rows ops init (t+1) (true,p.a)).value=-B)
    (hrb:(rows ops init (t+1) (true,p.b)).value=-(B-w))
    (hrc:(rows ops init (t+1) (true,p.c)).value=-H) :
    clipR K (permR p (asR (t+1) (rows ops init (t+1))))=rankE (joint A B w H) initial := by
  have ha:=cap_other_old ops init t p.a p.c w hop p.ac
  have hb:=cap_other_old ops init t p.b p.c w hop p.bc
  have hc:=cap_attained_fresh ops init t p.c w hop hdc
  have hsa:=cap_demand_old ops init t p.a p.c w hop
  have hsb:=cap_demand_old ops init t p.b p.c w hop
  have hsc:=cap_demand_old ops init t p.c p.c w hop
  have hA:A<K:=by omega
  have hwK:w<K:=by omega
  have hfa:¬t+1≤(rows ops init (t+1) (false,p.a)).birth:=by omega
  have hfb:¬t+1≤(rows ops init (t+1) (false,p.b)).birth:=by omega
  have hga:¬t+1≤(rows ops init (t+1) (true,p.a)).mark:=by omega
  have hgb:¬t+1≤(rows ops init (t+1) (true,p.b)).mark:=by omega
  have hgc:¬t+1≤(rows ops init (t+1) (true,p.c)).mark:=by omega
  simp [clipR,permR,atR_asR,project,clipRank,hda,hdb,hdc,hra,hrb,hrc,hA,hK,hwK,hfa,hfb,hc,hga,hgb,hgc,rankE,initial,GilbertQ2PriorityOrigins.select,GilbertQ2PriorityOrigins.rank,leafVal,value,joint,newD,newS]

#print axioms exact_joint_start_rank
end GilbertQ2JointStartRank
