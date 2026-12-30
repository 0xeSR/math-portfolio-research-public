import Q2TraceOpBridge
namespace GilbertQ2FullTraceBridge
open GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge GilbertQ2ActualTraceRank GilbertQ2TraceOpBridge
open Q2TraceBuild Q2ChosenTrace
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem row_eq (a b:R) (h:∀ n:Node,atR a n=atR b n) : a=b := by
  have h0:=h (false,0);have h1:=h (false,1);have h2:=h (false,2)
  have h3:=h (true,0);have h4:=h (true,1);have h5:=h (true,2)
  cases a;cases b;simp [atR] at *;simp_all

theorem actual_r_step (K:Int) (cut:Nat) (ops:Nat→Op) (init:State) (t:Nat)
    (hcut:cut≤t+1) (hk:rightK K (ops t)) (hn:upperNN (asR cut (rows ops init t))) :
    asR cut (rows ops init (t+1))=unclipRankStep K (asR cut (rows ops init t)) (convert (ops t)) := by
  apply row_eq
  intro n
  rw [atR_asR,←actual_choice_rank cut ops init t n hcut,actual_rank_step K _ _ _ hk hn]

def segment (ops:Nat→Op) (t:Nat) : Nat→List GilbertQ2JointReplay.Op
  | 0=>[]
  | len+1=>convert (ops t)::segment ops (t+1) len

theorem actual_r_segment (K:Int) (cut:Nat) (ops:Nat→Op) (init:State) (t len:Nat)
    (hcut:cut≤t+1)
    (hk:∀ k,t≤k→k<t+len→rightK K (ops k))
    (hn:∀ k,t≤k→k<t+len→upperNN (asR cut (rows ops init k))) :
    asR cut (rows ops init (t+len))=unclipRankRun K (asR cut (rows ops init t)) (segment ops t len) := by
  induction len generalizing t with
  | zero=>rfl
  | succ len ih=>
    have hstep:=actual_r_step K cut ops init t hcut (hk t (by omega) (by omega)) (hn t (by omega) (by omega))
    have ht:=ih (t+1) (by omega) (fun k h0 h1=>hk k (by omega) (by omega)) (fun k h0 h1=>hn k (by omega) (by omega))
    rw [show t+(len+1)=t+1+len by omega,ht]
    simp only [segment,unclipRankRun]
    rw [←hstep]

/- Actual selected full timestamps on any legal interval agree with
   the clipped joint recurrence on all genuine upper and demand
   coordinates, after coarsening timestamps to a relative cutoff. -/
theorem full_trace_rank_bridge (K:Int) (cut:Nat) (ops:Nat→Op) (init:State) (t len:Nat)
    (hcut:cut≤t+1)
    (hk:∀ k,t≤k→k<t+len→rightK K (ops k))
    (hn:∀ k,t≤k→k<t+len→upperNN (asR cut (rows ops init k)))
    (hd:nonpos (asR cut (rows ops init t)))
    (hw:rankLocalOK K (segment ops t len)) :
    clipR K (asR cut (rows ops init (t+len)))=
      rankRun K (clipR K (asR cut (rows ops init t))) (segment ops t len) := by
  rw [actual_r_segment K cut ops init t len hcut hk hn,rank_clipped_run K _ _ hd hw]

#print axioms full_trace_rank_bridge
end GilbertQ2FullTraceBridge
