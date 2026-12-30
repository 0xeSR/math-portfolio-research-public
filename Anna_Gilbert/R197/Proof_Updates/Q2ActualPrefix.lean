import Q2JointProfileBridge
import Q2Disjoint
namespace GilbertQ2ActualPrefix
open GilbertQ2JointReplay GilbertQ2JointThreshold GilbertQ2JointExpiry GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge GilbertQ2ActualTraceRank GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2JointProfileBridge
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem preference_value (a b:Ranked) : (prefer a b).v=min a.v b.v := by
  unfold prefer
  split
  · omega
  · split
    · omega
    · change a.v=min a.v b.v
      omega

theorem rankStep_values (K:Int) (r:GilbertQ2PriorityRecurrence.R) (o:GilbertQ2JointReplay.Op) : rankValues (rankStep K r o)=advance K (rankValues r) o := by
  cases o <;> simp [rankValues,rankStep,advance,preference_value,plusRank,fresh,marking] <;> omega

theorem rankRun_values (K:Int) (r:GilbertQ2PriorityRecurrence.R) (ops:List GilbertQ2JointReplay.Op) : rankValues (rankRun K r ops)=run K (rankValues r) ops := by
  induction ops generalizing r with
  | nil=>rfl
  | cons o t ih=>simp only [rankRun,run];rw [ih,rankStep_values]

theorem norm_upper (cut:Nat) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat)
    (hn:Norm (numerical ops init t)) : upperNN (asR cut (rows ops init t)) := by
  have ha:=hn.1 0;have hb:=hn.1 1;have hc:=hn.1 2
  simp [upperNN,asR,project,rows_numeric]
  unfold D Q2Disjoint.R at ha hb hc
  omega

theorem norm_nonpos (cut:Nat) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat)
    (hn:Norm (numerical ops init t)) : nonpos (asR cut (rows ops init t)) := by
  have ha:=hn.1 0;have hb:=hn.1 1;have hc:=hn.1 2
  simp [nonpos,asR,project,rows_numeric]
  unfold Q2Disjoint.R at ha hb hc
  omega

theorem actual_profile_segment (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t len:Nat)
    (hk:∀ k,t≤k→k<t+len→rightK K (ops k))
    (hn:∀ k,t≤k→k≤t+len→Norm (numerical ops init k))
    (hw:rankLocalOK K (permSegment p ops t len)) :
    actualP K p ops init (t+len)=run K (actualP K p ops init t) (permSegment p ops t len) := by
  have h:=perm_full_trace_bridge K p 0 ops init t len (by omega) hk
    (fun k h1 h2=>norm_upper 0 ops init k (hn k h1 (by omega)))
    (norm_nonpos 0 ops init t (hn t (by omega) (by omega))) hw
  have he:=congrArg rankValues h
  rw [actual_rankValues,rankRun_values,actual_rankValues] at he
  exact he

theorem actual_triangle (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat)
    (hK:0≤K) (hn:Norm (numerical ops init t)) :
    (actualP K p ops init t).db≤(actualP K p ops init t).da+(actualP K p ops init t).dc := by
  have ht:=hn.2.1 p.b p.a p.c p.ab.symm p.bc p.ac
  have ha:=hn.1 p.a
  have hc:=hn.1 p.c
  unfold D Q2Disjoint.R at *
  simp [actualP]
  omega

/- A genuinely finite staying upper coordinate has exact motion in
   the clipped profile. A drop that moves it cannot be selected. -/
theorem stay_converted (p:Perm) (o:Q2TraceBuild.Op) (d:Int)
    (h:Origin.ordinary p.b d∈ordinaryArcs o p.b) :
    bOrdinaryAllowed (convert (permOp p o)) ∧ moveB (convert (permOp p o))=d := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases fin3 a with rfl|rfl|rfl <;> rcases fin3 b with rfl|rfl|rfl <;> rcases fin3 c with rfl|rfl|rfl <;> try contradiction
  all_goals cases o with
  | idle=>simp [ordinaryArcs,permOp,convert,bOrdinaryAllowed,moveB] at *;omega
  | upper i w=>rcases fin3 i with rfl|rfl|rfl <;> simp [ordinaryArcs,other,permOp,newSlot,convert,bOrdinaryAllowed,moveB] at * <;> omega
  | lower i w=>rcases fin3 i with rfl|rfl|rfl <;> simp [ordinaryArcs,permOp,newSlot,convert,bOrdinaryAllowed,moveB] at * <;> omega
  | keep i w=>rcases fin3 i with rfl|rfl|rfl <;> simp [ordinaryArcs,permOp,newSlot,convert,bOrdinaryAllowed,moveB] at * <;> omega
  | remove i q k io=>cases io <;> rcases fin3 i with rfl|rfl|rfl <;> simp [ordinaryArcs,permOp,newSlot,convert,bOrdinaryAllowed,moveB] at * <;> omega

#print axioms actual_profile_segment
#print axioms actual_triangle
#print axioms stay_converted
end GilbertQ2ActualPrefix
