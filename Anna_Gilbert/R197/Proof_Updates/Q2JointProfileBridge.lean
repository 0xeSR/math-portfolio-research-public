import Q2JointStartRank
import Q2JointPrincipal
namespace GilbertQ2JointProfileBridge
open GilbertQ2JointReplay GilbertQ2ActualExpansion GilbertQ2ActualExtrema GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge GilbertQ2ActualTraceRank GilbertQ2TraceOpBridge GilbertQ2FullTraceBridge GilbertQ2PermutationBridge GilbertQ2JointStartRank
open Q2TraceBuild Q2ChosenTrace
set_option autoImplicit false
set_option maxHeartbeats 4000000

def rankValues (r:R) : P := ⟨r.da.v,r.db.v,r.dc.v,-r.ra.v,-r.rb.v,-r.rc.v⟩
def actualP (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) : P :=
  ⟨min K (numerical ops init t (false,p.a)),min K (numerical ops init t (false,p.b)),min K (numerical ops init t (false,p.c)),
    -numerical ops init t (true,p.a),-numerical ops init t (true,p.b),-numerical ops init t (true,p.c)⟩

theorem clipRank_value (K:Int) (r:Ranked) : (clipRank K r).v=min K r.v := by
  unfold clipRank fresh
  split
  · omega
  · change K=min K r.v
    omega

theorem actual_rankValues (K:Int) (p:Perm) (cut:Nat) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) :
    rankValues (clipR K (permR p (asR cut (rows ops init t))))=actualP K p ops init t := by
  simp [rankValues,clipR,permR,atR_asR,project,clipRank_value,actualP,rows_numeric]

theorem rankValues_expression (p:P) (e:E) : rankValues (rankE p e)=interpret p e := by
  simp [rankValues,rankE,interpret,select_numeric]

theorem rankValues_run (K:Int) (p:P) (ops:List GilbertQ2JointReplay.Op) :
    rankValues (rankRun K (rankE p initial) ops)=run K p ops := by
  rw [←actual_relative_init K p ops,rankValues_expression,actual_expansion]

/- Exact clipped joint profile at every prefix of an actual selected
   timestamp-history continuation. This supplies actual same-label
   table rows to the extremal proof without copying trace values. -/
theorem actual_joint_segment (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t len:Nat) (A B w H:Int)
    (hop:ops t=.upper p.c w) (hK:A+w<K) (hw:0<w) (hAB:B≤A) (hBw:w<B)
    (hda:(rows ops init (t+1) (false,p.a)).value=A)
    (hdb:(rows ops init (t+1) (false,p.b)).value=A+w)
    (hdc:(rows ops init (t+1) (false,p.c)).value=w)
    (hra:(rows ops init (t+1) (true,p.a)).value=-B)
    (hrb:(rows ops init (t+1) (true,p.b)).value=-(B-w))
    (hrc:(rows ops init (t+1) (true,p.c)).value=-H)
    (hk:∀ k,t+1≤k→k<t+1+len→rightK K (ops k))
    (hn:∀ k,t+1≤k→k<t+1+len→upperNN (asR (t+1) (rows ops init k)))
    (hd:nonpos (asR (t+1) (rows ops init (t+1))))
    (hweights:rankLocalOK K (permSegment p ops (t+1) len)) :
    actualP K p ops init (t+1+len)=run K (joint A B w H) (permSegment p ops (t+1) len) ∧
    clipR K (permR p (asR (t+1) (rows ops init (t+1+len))))=
      rankRun K (rankE (joint A B w H) initial) (permSegment p ops (t+1) len) := by
  have hstart:=exact_joint_start_rank K p ops init t A B w H hop hK hw hAB hBw hda hdb hdc hra hrb hrc
  have hr:=perm_full_trace_bridge K p (t+1) ops init (t+1) len (by omega) hk hn hd hweights
  rw [hstart] at hr
  refine ⟨?_,hr⟩
  have hh:=congrArg rankValues hr
  rw [actual_rankValues,rankValues_run] at hh
  exact hh

#print axioms actual_joint_segment
end GilbertQ2JointProfileBridge
