import Q2GenuineTrace
import Q2CenterPrincipal
namespace GilbertQ2ActualCenterClosure
open GilbertQ2JointReplay GilbertQ2JointThreshold GilbertQ2JointExpiry GilbertQ2ActualExpansion GilbertQ2ActualExtrema GilbertQ2PriorityOrigins GilbertQ2PriorityRecurrence GilbertQ2RankClipping GilbertQ2TimestampBridge GilbertQ2ActualTraceRank GilbertQ2TraceOpBridge GilbertQ2PermutationBridge GilbertQ2JointStartRank GilbertQ2JointProfileBridge GilbertQ2ActualPrefix GilbertQ2ActualJointStay GilbertQ2ActualLegal GilbertQ2ActualAtomsBridge GilbertQ2GenuineTrace GilbertQ2CenterPrincipal GilbertQ2CenterFinite GilbertQ2Repair GilbertQ2LongDictionary
open Q2TraceBuild Q2ChosenTrace Q2Disjoint Q2Offsets Q2History Q2Centers
set_option autoImplicit false
set_option maxHeartbeats 10000000

/- Fixed finite layer catalogue, shared across all retained schedules.
   The lookup includes time, cost, pending choice, direction, cap and
   records the actual clipped reachable layer. The actual continuation
   must preserve the label and a retained prefix has no strict dominator.
   These are the exact dominance-table invariants, not a center oracle. -/
def LayerOK (K:Int) (ops:Nat→Q2TraceBuild.Op) (init:State) (T:Nat)
    (labels:List Nat) (layers:Nat→List P) (weight:Nat→Int) : Prop :=
  ∀ t u:Nat,∀ p:Perm,∀ w:Int,t<u→u<T→ops t=.upper p.c w→
  ∃ l,l∈labels∧weight l=w∧actualP K p ops init (t+1)∈layers l∧
    ∀ q,q∈layers l→legalRun K q (permSegment p ops (t+1) (u-(t+1)))→
      ¬StrictDom (actualP K p ops init u) (run K q (permSegment p ops (t+1) (u-(t+1))))

/- Actual mixed centers, not supplied by a center-dictionary callback.
   The interval and two chosen switches are produced by Q2Centers;
   every extremal replay prerequisite below is extracted from them. -/
theorem actual_mixed_center_closure (K:Int) (ops:Nat→Q2TraceBuild.Op) (init:State) (T:Nat)
    (M:Motion) (atoms:List Int) (labels:List Nat) (layers:Nat→List P) (weight:Nat→Int)
    (hD:DictionaryOK ops init M T atoms) (hSym:Symmetric atoms) (hK:0≤K)
    (hn:∀ k≤T,Norm (numerical ops init k))
    (hu:∀ k<T,∀ c w,ops k=.upper c w→0<w)
    (hk:∀ k<T,∀ c w,ops k=.keep c w→0≤w)
    (hmark:∀ k<T,∀ j d i,Origin.mark j d∈origins (ops k) (true,i)→-K≤d)
    (hReset:∀ k<T,rightK K (ops k))
    (hLocal:∀ p:Perm,∀ t len,t+len≤T→rankLocalOK K (permSegment p ops t len))
    (hLayer:LayerOK K ops init T labels layers weight)
    (n m:Node) (H:Hist ops init T n) (G:Hist ops init T m) (lo hi:Nat)
    (hHa:H.start≤lo) (hGa:G.start≤lo) (hhi:hi≤T) (hBlock:JointBlock H G lo hi)
    (hHsign:(H.path hi).1=false) (hGsign:(G.path hi).1=true)
    (hHgen:¬nongenuine K n (rows ops init T n).value) (hGneg:(rows ops init T m).value<0) :
    (rows ops init hi (H.path hi)).value-(rows ops init hi (G.path hi)).value∈centers (words atoms 50) labels (extremum layers weight) := by
  obtain ⟨t,u,c,w,X,Y,Z,htu,huhi,hjt,hju,hHt,hGt,hSigns,hNo,hBirth,hMark,_hCapBirth,hStay,hop,hac,hbc,hw,hXY,hYw,hZ,hZw,hDX,hDY,hDC,hRX,hRY,hRC,hSimple,hDiff⟩:=mixed_joint_actual H G M atoms hD hSym lo hi hHa hGa hhi hBlock hHsign hGsign hGneg hn hu hk
  let p:Perm:=⟨(H.path t).2,(H.path (t+1)).2,c,hjt.2.2.1.2,hac,hbc⟩
  let len:=u-(t+1)
  have hlen:t+1+len=u:=by unfold len;omega
  have htuT:u<T:=by omega
  have hfin (k:Nat) (h1:t+1≤k) (h2:k≤u) : D (numerical ops init k) p.b<K := by
    have hs:=(hSigns k (by omega) (by omega)).1
    have hp:=(hStay k h1 h2).1
    have hh:=earlier_distance_finite H K k (by omega) (by omega) hu hk hmark hHgen hs
    have hnode:H.path k=(false,p.b):=Prod.ext hs hp
    rw [hnode,rows_numeric] at hh
    exact hh
  have hKX:X+w<K:=by have hh:=hfin (t+1) (by omega) (by omega);change D (numerical ops init (t+1)) (H.path (t+1)).2<K at hh;omega
  have hop':ops t=.upper p.c w:=hop
  have hda:(rows ops init (t+1) (false,p.a)).value=X:=by rw [rows_numeric];exact hDX
  have hdb:(rows ops init (t+1) (false,p.b)).value=X+w:=by rw [rows_numeric];exact hDY
  have hdc:(rows ops init (t+1) (false,p.c)).value=w:=by rw [rows_numeric];exact hDC
  have hra:(rows ops init (t+1) (true,p.a)).value=-Y:=by rw [rows_numeric];change -numerical ops init (t+1) (true,(H.path t).2)=Y at hRX;change numerical ops init (t+1) (true,(H.path t).2)=-Y;omega
  have hrb:(rows ops init (t+1) (true,p.b)).value=-(Y-w):=by rw [rows_numeric];change -numerical ops init (t+1) (true,(H.path (t+1)).2)=Y-w at hRY;change numerical ops init (t+1) (true,(H.path (t+1)).2)=-(Y-w);omega
  have hrc:(rows ops init (t+1) (true,p.c)).value=-Z:=by rw [rows_numeric];unfold Q2Disjoint.R at hRC;change numerical ops init (t+1) (true,c)=-Z;omega
  have hloc:=hLocal p (t+1) len (by omega)
  have hreset:∀ k,t+1≤k→k<t+1+len→rightK K (ops k):=fun k _ h2=>hReset k (by omega)
  have hnorm:∀ k,t+1≤k→k≤t+1+len→Norm (numerical ops init k):=fun k _ h2=>hn k (by omega)
  have hstart:=exact_joint_start_rank K p ops init t X Y w Z hop' hKX hw hXY hYw hda hdb hdc hra hrb hrc
  have hstartP:actualP K p ops init (t+1)=joint X Y w Z:=by
    have hh:=congrArg rankValues hstart
    rw [actual_rankValues,rankValues_expression,interpretation_initial] at hh
    exact hh
  have hprefix:=actual_joint_segment K p ops init t len X Y w Z hop' hKX hw hXY hYw hda hdb hdc hra hrb hrc hreset
    (fun k h1 h2=>norm_upper (t+1) ops init k (hn k (by omega))) (norm_nonpos (t+1) ops init (t+1) (hn (t+1) (by omega))) hloc
  rw [hlen] at hprefix
  have hst:∀ k,t+1≤k→k<t+1+len→∃ d,Ordinary ops init k false p.b p.b d:=by
    intro k h1 h2
    have hh:=(ordinary_if_nomark H k (by omega) (by omega) (hNo k (by omega) (by omega)).1).2
    have hs:=(hSigns k (by omega) (by omega)).1
    have hs1:=(hStay k h1 (by omega)).1
    have hs2:=(hStay (k+1) (by omega) (by omega)).1
    rw [hs,hs1,hs2] at hh
    exact ⟨H.delta k,hh⟩
  have hstayRun:=actual_stay_run K p ops init (t+1) len hK hreset hnorm hloc
    (fun k h1 h2=>hfin k h1 (by omega)) hst
  rw [hstartP] at hstayRun
  have hlegal:=actual_legal_segment K p ops init (t+1) len hreset hnorm hloc
  rw [hstartP] at hlegal
  have hsecondOrd:Ordinary ops init u false p.b (H.path (u+1)).2 (H.delta u):=by
    have hh:=(ordinary_if_nomark H u (by omega) (by omega) (hNo u (by omega) (by omega)).1).2
    rw [(hSigns u (by omega) (by omega)).1,(hStay u (by omega) (by omega)).1] at hh
    exact hh
  have hne:p.b≠(H.path (u+1)).2:=by
    have h:=hju.2.2.1.2
    rw [(hStay u (by omega) (by omega)).1] at h
    exact h
  obtain ⟨c2,v,hop2,_,_,hdelta⟩:=switch_upper (ordinary_available hsecondOrd) hne
  have hv:0<v:=hu u (by omega) c2 v hop2
  have hsecondOrd':Ordinary ops init u false p.b (H.path (u+1)).2 v:=by rwa [hdelta] at hsecondOrd
  have hfin2:D (numerical ops init u) p.b+v<K:=by
    have hg:=earlier_distance_finite H K (u+1) (by omega) (by omega) hu hk hmark hHgen (hSigns (u+1) (by omega) (by omega)).1
    have he:=ordinary_value hsecondOrd'
    have hnode:H.path (u+1)=(false,(H.path (u+1)).2):=Prod.ext (hSigns (u+1) (by omega) (by omega)).1 rfl
    rw [hnode,rows_numeric] at hg
    unfold D;omega
  have hsw:=actual_second_switch K p ops init u (H.path (u+1)).2 v hne hsecondOrd' hv hfin2
  rw [hprefix.1] at hsw
  have hNeg0:=demand_value_earlier G u T (by omega) (by omega) (Nat.le_refl _) (hSigns u (by omega) (by omega)).2 hu hk
  rw [G.endpoint] at hNeg0
  have hGnode:G.path u=(true,p.b):=Prod.ext (hSigns u (by omega) (by omega)).2 (hStay u (by omega) (by omega)).2
  have hHnode:H.path u=(false,p.b):=Prod.ext (hSigns u (by omega) (by omega)).1 (hStay u (by omega) (by omega)).1
  rw [hGnode,rows_numeric] at hNeg0
  have hnegative:0<(run K (joint X Y w Z) (permSegment p ops (t+1) len)).rb:=by rw [←hprefix.1];simp [actualP];omega
  rw [hHnode] at hBirth
  rw [hGnode] at hMark
  have hpriorityD:(rankRun K (rankE (joint X Y w Z) initial) (permSegment p ops (t+1) len)).db.fresh=false:=by
    rw [←hprefix.2]
    have hfv:=hfin u (by omega) (by omega)
    unfold D at hfv
    have hx:¬t+1≤(rows ops init u (false,p.b)).birth:=by omega
    simp [clipR,permR,atR_asR,project,clipRank,rows_numeric,hfv,hx]
  have hpriorityS:(rankRun K (rankE (joint X Y w Z) initial) (permSegment p ops (t+1) len)).rb.fresh=false:=by
    rw [←hprefix.2]
    have hx:¬t+1≤(rows ops init u (true,p.b)).mark:=by omega
    simp [clipR,permR,atR_asR,project,hx]
  obtain ⟨l,hl,hweight,hmem,hreplay⟩:=hLayer t u p w htu htuT hop'
  rw [hstartP] at hmem
  rw [hprefix.1] at hreplay
  let finish:P→Prop:=fun q=>¬StrictDom (run K (joint X Y w Z) (permSegment p ops (t+1) len)) q
  have hreach:∀ q,q∈layers l→legalRun K q (permSegment p ops (t+1) len)→finish (run K q (permSegment p ops (t+1) len)):=hreplay
  have hmax:GilbertQ2ExtremalReplay.Maximal (run K (joint X Y w Z) (permSegment p ops (t+1) len)) finish:=by intro q hq;exact hq
  have hweights:weightsOK (permSegment p ops (t+1) len):=by
    have aux:∀ os:List GilbertQ2JointReplay.Op,rankLocalOK K os→weightsOK os:=by
      intro os h;induction os with
      | nil=>trivial
      | cons o os ih=>
        have hh:0≤GilbertQ2Sentinel.amount o∧GilbertQ2Sentinel.amount o<K∧rankLocalOK K os:=h
        refine ⟨?_,ih hh.2.2⟩
        cases o <;> first | exact True.intro | exact hh.1
    exact aux _ hloc
  have hsimple:WordRep atoms 50 X∨WordRep atoms 50 Y∨WordRep atoms 50 (X+Y):=hSimple.elim (fun h=>Or.inl (rep_bridge _ _ _ h)) (fun h=>h.elim (fun h=>Or.inr (Or.inl (rep_bridge _ _ _ h))) (fun h=>Or.inr (Or.inr (rep_bridge _ _ _ h))))
  rw [hDiff]
  apply mixed_center_principal atoms labels layers weight l (permMotion p M) T (t+1) K X Y Z v (permSegment p ops (t+1) len) finish
  · simpa [hweight] using hreach
  · exact hl
  · exact hD.zero
  · rw [hweight];exact cap_atom ops init M T atoms hD t (by omega) p.c w hop'
  · exact actual_intervals p ops init M T atoms hD
  · have hh:(permSegment p ops (t+1) len).length=len:=by
      have aux:∀ t len,(permSegment p ops t len).length=len:=by intro t len;induction len generalizing t with | zero=>rfl | succ len ih=>simp [permSegment,ih]
      exact aux _ _
    omega
  · exact actual_nominal_match p ops init M T atoms hD (t+1) len (by omega)
  · exact actual_cap_alphabet p ops init M T atoms hD (t+1) len (by omega)
  · simpa [hweight] using hmem
  · exact hXY
  · simpa [hweight] using hYw
  · simpa [hweight] using hw
  · exact hZ
  · simpa [hweight] using hZw
  · exact hv
  · exact hweights
  · exact hstayRun.1
  · simpa [hweight] using hlegal
  · simpa [hweight] using hstayRun.2
  · simpa [hweight] using hsw
  · simpa [hweight] using hmax
  · simpa [hweight] using hnegative
  · simpa [hweight] using hpriorityD
  · simpa [hweight] using hpriorityS
  · exact hsimple

#print axioms actual_mixed_center_closure
end GilbertQ2ActualCenterClosure
