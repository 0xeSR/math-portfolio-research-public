import Q2ActualJointStay
namespace GilbertQ2ActualLegal
open GilbertQ2JointReplay GilbertQ2Sentinel GilbertQ2RankClipping GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2JointProfileBridge GilbertQ2ActualPrefix
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem cap_legal_actual (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) (i:Fin 3) (w:Int)
    (hop:ops t=.upper i w) (hn:Norm (numerical ops init (t+1))) : Q2Disjoint.R (numerical ops init t) i≤w := by
  have hx:=upper_bounds i w (numerical ops init t)
  have ht: numerical ops init (t+1)=update (.upper i w) (numerical ops init t):=by simp [numerical,hop]
  rw [ht] at hn
  have hh:= (hn.1 i).2
  have hr:=hx.2.2 i
  omega

theorem lower_legal_actual (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat) (i:Fin 3) (w:Int)
    (hop:ops t=.lower i w) (hn:Norm (numerical ops init (t+1))) : w≤D (numerical ops init t) i := by
  have ht: numerical ops init (t+1)=update (.lower i w) (numerical ops init t):=by simp [numerical,hop]
  rw [ht] at hn
  have hh: w≤Q2Disjoint.R (update (.lower i w) (numerical ops init t)) i:=by
    simp [Q2Disjoint.R,update,origins,ordinaryArcs,freshArcs,evalOrigin,List.min?_cons]
    omega
  have hD:=lowerD i w (numerical ops init t) i
  have hR:Q2Disjoint.R (update (.lower i w) (numerical ops init t)) i≤D (update (.lower i w) (numerical ops init t)) i:=(hn.1 i).2
  omega

theorem actual_legal_step (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t:Nat)
    (hn:Norm (numerical ops init (t+1))) (hw:amount (convert (permOp p (ops t)))≤K) : legal (actualP K p ops init t) (convert (permOp p (ops t))) := by
  cases hop:ops t with
  | idle=>trivial
  | keep i w=>
    simp only [permOp,convert]
    split <;> first | trivial | (split <;> trivial)
  | remove i q k io=>
    simp only [permOp,convert]
    split <;> first | trivial | (split <;> trivial)
  | upper i w=>
    have h:=cap_legal_actual ops init t i w hop hn
    by_cases ha:i=p.a
    · subst i
      simpa [hop,permOp,newSlot,convert,legal,actualP,Q2Disjoint.R] using h
    · by_cases hb:i=p.b
      · subst i
        simpa [hop,permOp,newSlot,convert,legal,actualP,Q2Disjoint.R,ha] using h
      · have he:i=p.c:=by have h1:=p.ab;have h2:=p.ac;have h3:=p.bc;omega
        subst i
        simpa [hop,permOp,newSlot,convert,legal,actualP,Q2Disjoint.R,ha,hb] using h
  | lower i w=>
    have h:=lower_legal_actual ops init t i w hop hn
    by_cases ha:i=p.a
    · subst i
      simp [hop,permOp,newSlot,convert,legal,actualP,amount] at hw ⊢
      unfold D at h
      omega
    · by_cases hb:i=p.b
      · subst i
        simp [hop,permOp,newSlot,convert,legal,actualP,amount,ha] at hw ⊢
        unfold D at h;omega
      · have he:i=p.c:=by have h1:=p.ab;have h2:=p.ac;have h3:=p.bc;omega
        subst i
        simp [hop,permOp,newSlot,convert,legal,actualP,amount,ha,hb] at hw ⊢
        unfold D at h;omega

theorem actual_legal_segment (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t len:Nat)
    (hk:∀ k,t≤k→k<t+len→rightK K (ops k))
    (hn:∀ k,t≤k→k≤t+len→Norm (numerical ops init k))
    (hw:rankLocalOK K (permSegment p ops t len)) :
    legalRun K (actualP K p ops init t) (permSegment p ops t len) := by
  induction len generalizing t with
  | zero=>trivial
  | succ len ih=>
    have hww:0≤amount (convert (permOp p (ops t)))∧amount (convert (permOp p (ops t)))<K∧rankLocalOK K (permSegment p ops (t+1) len):=hw
    have htail:=ih (t+1) (fun k h1 h2=>hk k (by omega) (by omega)) (fun k h1 h2=>hn k (by omega) (by omega)) hww.2.2
    have hp:=actual_profile_segment K p ops init t 1 (fun k h1 h2=>hk k (by omega) (by omega))
      (fun k h1 h2=>hn k (by omega) (by omega)) ⟨hww.1,hww.2.1,True.intro⟩
    change actualP K p ops init (t+1)=advance K (actualP K p ops init t) (convert (permOp p (ops t))) at hp
    simp only [permSegment,legalRun]
    exact ⟨actual_legal_step K p ops init t (hn (t+1) (by omega) (by omega)) (by omega),hp ▸ htail⟩

#print axioms actual_legal_segment
end GilbertQ2ActualLegal
