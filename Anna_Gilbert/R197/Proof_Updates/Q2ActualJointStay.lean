import Q2ActualPrefix
namespace GilbertQ2ActualJointStay
open GilbertQ2JointReplay GilbertQ2JointThreshold GilbertQ2JointExpiry GilbertQ2PriorityOrigins GilbertQ2RankClipping GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2JointProfileBridge GilbertQ2ActualPrefix
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_stay_run (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (t len:Nat)
    (hK:0≤K)
    (hk:∀ k,t≤k→k<t+len→rightK K (ops k))
    (hn:∀ k,t≤k→k≤t+len→Norm (numerical ops init k))
    (hw:rankLocalOK K (permSegment p ops t len))
    (hfin:∀ k,t≤k→k≤t+len→D (numerical ops init k) p.b<K)
    (hst:∀ k,t≤k→k<t+len→∃ d,Ordinary ops init k false p.b p.b d) :
    bOrdinaryRun (permSegment p ops t len) ∧
      jointDistanceRun K (actualP K p ops init t) (permSegment p ops t len) := by
  induction len generalizing t with
  | zero=>exact ⟨True.intro,True.intro⟩
  | succ len ih=>
    have hww:0≤GilbertQ2Sentinel.amount (convert (permOp p (ops t)))∧GilbertQ2Sentinel.amount (convert (permOp p (ops t)))<K∧rankLocalOK K (permSegment p ops (t+1) len):=hw
    have htail:=ih (t+1) (fun k h1 h2=>hk k (by omega) (by omega))
      (fun k h1 h2=>hn k (by omega) (by omega)) hww.2.2
      (fun k h1 h2=>hfin k (by omega) (by omega)) (fun k h1 h2=>hst k (by omega) (by omega))
    obtain ⟨d,hd⟩:=hst t (by omega) (by omega)
    have hs:=stay_converted p (ops t) d (ordinary_available hd)
    have hv:=ordinary_value hd
    have hp:=actual_profile_segment K p ops init t 1 (fun k h1 h2=>hk k (by omega) (by omega))
      (fun k h1 h2=>hn k (by omega) (by omega)) ⟨hww.1,hww.2.1,True.intro⟩
    change actualP K p ops init (t+1)=advance K (actualP K p ops init t) (convert (permOp p (ops t))) at hp
    have hf0:=hfin t (by omega) (by omega)
    have hf1:=hfin (t+1) (by omega) (by omega)
    unfold D at hf0 hf1
    have hdb:(actualP K p ops init (t+1)).db=(actualP K p ops init t).db+moveB (convert (permOp p (ops t))) := by
      simp only [actualP]
      omega
    have ht:=actual_triangle K p ops init (t+1) hK (hn (t+1) (by omega) (by omega))
    simp only [permSegment,bOrdinaryRun,jointDistanceRun]
    refine ⟨⟨hs.1,htail.1⟩,?_⟩
    rw [←hp]
    exact ⟨hdb,ht,htail.2⟩

/- Any actual switch out of common B entails one of the two possible
   other slots is the destination, with the corresponding upper
   bound attaining the shifted B distance. -/
theorem actual_second_switch (K:Int) (p:Perm) (ops:Nat→Q2TraceBuild.Op) (init:State) (u:Nat) (j:Fin 3) (v:Int)
    (hneq:p.b≠j) (hor:Ordinary ops init u false p.b j v) (_hv:0<v)
    (hfin:D (numerical ops init u) p.b+v<K) :
    (actualP K p ops init u).db+v≤(actualP K p ops init u).da ∨
      (actualP K p ops init u).db+v≤(actualP K p ops init u).dc := by
  have h1:=ordinary_value hor
  have h2:Origin.ordinary j 0∈origins (ops u) (false,j):=by
    obtain ⟨c,w,he,_,_,_⟩:=switch_upper (ordinary_available hor) hneq
    rw [he];simp [origins,ordinaryArcs]
  have h3: numerical ops init (u+1) (false,j)≤numerical ops init u (false,j) := by
    have h:=(update_attains (ops u) (numerical ops init u) (false,j)).2 (.ordinary j 0) h2
    simpa [numerical,evalOrigin] using h
  have hj:j=p.a∨j=p.c:=by
    have hab:=p.ab
    have hac:=p.ac
    have hbc:=p.bc
    omega
  unfold D at hfin
  rcases hj with rfl|rfl
  · left; simp only [actualP];omega
  · right; simp only [actualP];omega

#print axioms actual_stay_run
#print axioms actual_second_switch
end GilbertQ2ActualJointStay
