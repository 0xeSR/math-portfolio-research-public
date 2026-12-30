import Q2FullTraceBridge
namespace GilbertQ2PermutationBridge
open GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge GilbertQ2ActualTraceRank GilbertQ2TraceOpBridge GilbertQ2FullTraceBridge
open Q2TraceBuild Q2ChosenTrace
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure Perm where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  ab : a≠b
  ac : a≠c
  bc : b≠c

def oldSlot (p:Perm) (i:Fin 3) : Fin 3 := if i=0 then p.a else if i=1 then p.b else p.c

def newSlot (p:Perm) (i:Fin 3) : Fin 3 := if i=p.a then 0 else if i=p.b then 1 else 2

def permR (p:Perm) (r:R) : R := ⟨atR r (false,p.a),atR r (false,p.b),atR r (false,p.c),atR r (true,p.a),atR r (true,p.b),atR r (true,p.c)⟩

def permOp (p:Perm) : Q2TraceBuild.Op→Q2TraceBuild.Op
  | .idle=>.idle
  | .upper i w=>.upper (newSlot p i) w
  | .lower i w=>.lower (newSlot p i) w
  | .keep i w=>.keep (newSlot p i) w
  | .remove i q K io=>.remove (newSlot p i) q K io

theorem perm_unclip_step (K:Int) (p:Perm) (r:R) (o:Q2TraceBuild.Op) :
    permR p (unclipRankStep K r (convert o))=unclipRankStep K (permR p r) (convert (permOp p o)) := by
  rcases p with ⟨a,b,c,hab,hac,hbc⟩
  rcases fin3 a with rfl|rfl|rfl <;> rcases fin3 b with rfl|rfl|rfl <;> rcases fin3 c with rfl|rfl|rfl <;> try contradiction
  all_goals cases o with
  | idle=>rfl
  | upper i w=>rcases fin3 i with rfl|rfl|rfl <;> rfl
  | lower i w=>rcases fin3 i with rfl|rfl|rfl <;> rfl
  | keep i w=>rcases fin3 i with rfl|rfl|rfl <;> rfl
  | remove i q k io=>rcases fin3 i with rfl|rfl|rfl <;> rfl

def permSegment (p:Perm) (ops:Nat→Q2TraceBuild.Op) (t:Nat) : Nat→List ROp
  | 0=>[]
  | len+1=>convert (permOp p (ops t))::permSegment p ops (t+1) len

theorem perm_segment_actual (K:Int) (p:Perm) (cut:Nat) (ops:Nat→Q2TraceBuild.Op) (init:State) (t len:Nat)
    (hcut:cut≤t+1)
    (hk:∀ k,t≤k→k<t+len→rightK K (ops k))
    (hn:∀ k,t≤k→k<t+len→upperNN (asR cut (rows ops init k))) :
    permR p (asR cut (rows ops init (t+len)))=
      unclipRankRun K (permR p (asR cut (rows ops init t))) (permSegment p ops t len) := by
  induction len generalizing t with
  | zero=>rfl
  | succ len ih=>
    have hstep:=actual_r_step K cut ops init t hcut (hk t (by omega) (by omega)) (hn t (by omega) (by omega))
    have ht:=ih (t+1) (by omega) (fun k h0 h1=>hk k (by omega) (by omega)) (fun k h0 h1=>hn k (by omega) (by omega))
    rw [show t+(len+1)=t+1+len by omega,ht]
    simp only [permSegment,unclipRankRun]
    rw [←perm_unclip_step,←hstep]

theorem perm_nonpos (p:Perm) (r:R) (h:nonpos r) : nonpos (permR p r) := by
  rcases h with ⟨ha,hb,hc⟩
  rcases fin3 p.a with h1|h1|h1 <;> rcases fin3 p.b with h2|h2|h2 <;> rcases fin3 p.c with h3|h3|h3 <;>
    simp [nonpos,permR,atR,h1,h2,h3,ha,hb,hc]

theorem perm_full_trace_bridge (K:Int) (p:Perm) (cut:Nat) (ops:Nat→Q2TraceBuild.Op) (init:State) (t len:Nat)
    (hcut:cut≤t+1)
    (hk:∀ k,t≤k→k<t+len→rightK K (ops k))
    (hn:∀ k,t≤k→k<t+len→upperNN (asR cut (rows ops init k)))
    (hd:nonpos (asR cut (rows ops init t)))
    (hw:rankLocalOK K (permSegment p ops t len)) :
    clipR K (permR p (asR cut (rows ops init (t+len))))=
      rankRun K (clipR K (permR p (asR cut (rows ops init t)))) (permSegment p ops t len) := by
  rw [perm_segment_actual K p cut ops init t len hcut hk hn,rank_clipped_run K _ _ (perm_nonpos p _ hd) hw]

#print axioms perm_unclip_step
#print axioms perm_full_trace_bridge
end GilbertQ2PermutationBridge
