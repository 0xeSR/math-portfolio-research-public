import Q2ActualTraceRank
namespace GilbertQ2TraceOpBridge
open GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge GilbertQ2ActualTraceRank
open Q2TraceBuild Q2ChosenTrace
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev ROp := GilbertQ2JointReplay.Op

def convert : Q2TraceBuild.Op→ROp
  | .idle=>.ident
  | .upper i w=>if i=0 then .capA w else if i=1 then .capB w else .capC w
  | .lower i w=>if i=0 then .lowA w else if i=1 then .lowB w else .lowC w
  | .keep i w=>if i=0 then .keepA w else if i=1 then .keepB w else .keepC w
  | .remove i q _ io=>let w:=if io then q else 0; if i=0 then .dropA w else if i=1 then .dropB w else .dropC w

def rightK (K:Int) : Q2TraceBuild.Op→Prop
  | .remove _ _ k _=>k=K
  | _=>True

def upperNN (p:R) : Prop := 0≤p.da.v∧0≤p.db.v∧0≤p.dc.v

theorem prefer_comm (a b:Ranked) : prefer a b=prefer b a := by
  exact rel_antisymm _ _ (by rcases prefer_member b a with h|h <;> rw [h];exact prefer_second a b;exact prefer_first a b)
    (by rcases prefer_member a b with h|h <;> rw [h];exact prefer_second b a;exact prefer_first b a)

theorem prefer_assoc (a b c:Ranked) : prefer (prefer a b) c=prefer a (prefer b c) := by
  apply rel_antisymm
  · rcases prefer_member a (prefer b c) with h|h
    · rw [h]; exact rel_trans _ _ _ (prefer_first _ _) (prefer_first _ _)
    · rw [h]
      rcases prefer_member b c with h|h
      · rw [h]; exact rel_trans _ _ _ (prefer_first _ _) (prefer_second _ _)
      · rw [h]; exact prefer_second _ _
  · rcases prefer_member (prefer a b) c with h|h
    · rw [h]
      rcases prefer_member a b with h|h
      · rw [h];exact prefer_first _ _
      · rw [h];exact rel_trans _ _ _ (prefer_second _ _) (prefer_first _ _)
    · rw [h];exact rel_trans _ _ _ (prefer_second _ _) (prefer_second _ _)

theorem zero_dominates_mark (a:Ranked) (ha:0≤a.v) : prefer (fresh 0) (marking 0 a)=fresh 0 := by
  by_cases h:a.v=0
  · simp [prefer,fresh,marking,h]
  · have hp:0<a.v:=by omega
    simp [prefer,fresh,marking,hp]

theorem fin3 (i:Fin 3) : i=0∨i=1∨i=2 := by omega

/- Exact ordinary and marked origin lists of the actual history code
   reduce to the uncapped six-coordinate rank operation. In MR a
   zero lower-bound mark is redundant by nonnegative distances. -/
theorem actual_rank_step (K:Int) (o:Q2TraceBuild.Op) (p:R) (n:Node)
    (hk:rightK K o) (hn:upperNN p) :
    rankOriginStep o p n=atR (unclipRankStep K p (convert o)) n := by
  rcases n with ⟨s,i⟩
  rcases hn with ⟨ha,hb,hc⟩
  cases o with
  | idle=>
    cases s <;> rcases fin3 i with rfl|rfl|rfl <;>
      simp [rankOriginStep,origins,ordinaryArcs,freshArcs,coarseOrigin,bestOf,best,atR,unclipRankStep,convert,rankStep,plusRank]
  | upper j w=>
    cases s <;> rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl <;>
      simp [rankOriginStep,origins,ordinaryArcs,freshArcs,coarseOrigin,bestOf,best,atR,unclipRankStep,convert,rankStep,other,plusRank]
  | lower j w=>
    cases s <;> rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl <;>
      simp [rankOriginStep,origins,ordinaryArcs,freshArcs,coarseOrigin,bestOf,best,atR,unclipRankStep,convert,rankStep,other,plusRank]
  | keep j w=>
    cases s <;> rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl <;>
      simp [rankOriginStep,origins,ordinaryArcs,freshArcs,coarseOrigin,bestOf,best,atR,unclipRankStep,convert,plusRank]
    all_goals rw [prefer_comm _ (fresh 0),prefer_assoc]
  | remove j q k io=>
    change k=K at hk
    subst k
    cases io <;> cases s <;> rcases fin3 i with rfl|rfl|rfl <;> rcases fin3 j with rfl|rfl|rfl <;>
      simp [rankOriginStep,origins,ordinaryArcs,freshArcs,coarseOrigin,bestOf,best,atR,unclipRankStep,convert,rankStep,plusRank,zero_dominates_mark,ha,hb,hc]

#print axioms actual_rank_step
end GilbertQ2TraceOpBridge
