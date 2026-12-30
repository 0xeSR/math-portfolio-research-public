import KenyonCompleteComplexGauge
namespace KenyonEdgeCoordinates
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RimGraph R118Gauge KenyonMarginChamber KenyonChartValidity KenyonCompleteComplexGauge
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
structure EdgeData (K:Type) where
 A:Nat→K
 B:Nat→K
 R:Nat→K
 C:Nat→K
def VertexNormalized (m:Nat)(w:EdgeData K):Prop:=
 pre w.R m=1∧pre w.C m=1∧
 (∀i,m≤i→w.A i=0∧w.B i=0∧w.R i=0∧w.C i=0)∧
 ∀i,i<m→w.A i+w.B i+w.C i=1∧w.A i+w.B (prev m i)+w.R i=1
def encode (m:Nat)(v:Margins K):EdgeData K:=
 ⟨fun i=>if i<m then 1-v.R i-v.T-delta v.R v.C i else 0,
  fun i=>if i<m then v.T+delta v.R v.C (i+1) else 0,v.R,v.C⟩
def decode (m:Nat)(w:EdgeData K):Margins K:=⟨w.R,w.C,w.B (m-1)⟩
theorem delta_zero (R C:Nat→K):delta R C 0=0:=by unfold delta;change (0:K)-0=0;grind
theorem delta_end (m:Nat)(v:Margins K)(h:Normalized m v):delta v.R v.C m=0:=by unfold delta;rw[h.1,h.2.1];grind
theorem encode_B_last (m:Nat)(hm:0<m)(v:Margins K)(h:Normalized m v):
 (encode m v).B (m-1)=v.T:=by
 unfold encode
 simp only[if_pos (show m-1<m by omega)]
 have he:m-1+1=m:=by omega
 rw[he,delta_end m v h]
 grind
theorem encode_prev (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v)(i:Nat)(hi:i<m):
 (encode m v).B (prev m i)=v.T+delta v.R v.C i:=by
 unfold prev
 by_cases h:i=0
 · subst i
   rw[if_pos rfl,encode_B_last m hm v hn,delta_zero]
   grind
 · rw[if_neg h]
   change (if i-1<m then v.T+delta v.R v.C (i-1+1) else 0)=_
   rw[if_pos (by omega),show i-1+1=i by omega]
theorem encode_vertex (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v):VertexNormalized m (encode m v):=by
 refine ⟨hn.1,hn.2.1,?_,?_⟩
 · intro i hi
   have hN:=hn.2.2 i hi
   change (if i<m then 1-v.R i-v.T-delta v.R v.C i else 0)=0∧
       (if i<m then v.T+delta v.R v.C (i+1) else 0)=0∧v.R i=0∧v.C i=0
   rw[if_neg (by omega),if_neg (by omega)]
   exact ⟨rfl,rfl,hN.1,hN.2⟩
 · intro i hi
   have hA:(encode m v).A i=1-v.R i-v.T-delta v.R v.C i:=by
     change (if i<m then 1-v.R i-v.T-delta v.R v.C i else 0)=_
     rw[if_pos hi]
   have hB:(encode m v).B i=v.T+delta v.R v.C (i+1):=by
     change (if i<m then v.T+delta v.R v.C (i+1) else 0)=_
     rw[if_pos hi]
   have hP:=encode_prev m hm v hn i hi
   have hD:=delta_succ v.R v.C i
   rw[hA,hB,hP]
   change 1-v.R i-v.T-delta v.R v.C i+(v.T+delta v.R v.C (i+1))+v.C i=1∧
      1-v.R i-v.T-delta v.R v.C i+(v.T+delta v.R v.C i)+v.R i=1
   grind
theorem decode_normalized (m:Nat)(w:EdgeData K)(hn:VertexNormalized m w):Normalized m (decode m w):=by
 exact ⟨hn.1,hn.2.1,fun i hi=>⟨(hn.2.2.1 i hi).2.2.1,(hn.2.2.1 i hi).2.2.2⟩⟩
theorem decode_encode (m:Nat)(hm:0<m)(v:Margins K)(hn:Normalized m v):decode m (encode m v)=v:=by
 have h:=encode_B_last m hm v hn
 cases v with
 |mk R C T=>
   change (Margins.mk R C ((encode m ⟨R,C,T⟩).B (m-1)))=Margins.mk R C T
   rw[h]
theorem vertex_B_difference (m:Nat)(w:EdgeData K)(hn:VertexNormalized m w)(i:Nat)(hi:i<m):
 w.B i-w.B (prev m i)=w.R i-w.C i:=by
 have h:=hn.2.2.2 i hi
 grind
theorem vertex_B_formula (m:Nat)(_hm:0<m)(w:EdgeData K)(hn:VertexNormalized m w)(i:Nat)(hi:i<m):
 w.B i=w.B (m-1)+delta w.R w.C (i+1):=by
 induction i with
 |zero=>
   have h:=vertex_B_difference m w hn 0 hi
   have he:prev m 0=m-1:=rfl
   rw[he] at h
   rw[delta_succ,delta_zero]
   grind
 |succ i ih=>
   have h:=vertex_B_difference m w hn (i+1) hi
   have he:prev m (i+1)=i:=by unfold prev;simp
   rw[he,ih (by omega)] at h
   rw[delta_succ]
   grind
theorem vertex_A_formula (m:Nat)(hm:0<m)(w:EdgeData K)(hn:VertexNormalized m w)(i:Nat)(hi:i<m):
 w.A i=1-w.R i-w.B (m-1)-delta w.R w.C i:=by
 have hb:=vertex_B_formula m hm w hn i hi
 have h:=hn.2.2.2 i hi
 have ht:=delta_succ w.R w.C i
 grind
theorem encode_decode (m:Nat)(hm:0<m)(w:EdgeData K)(hn:VertexNormalized m w):encode m (decode m w)=w:=by
 have hA:∀i,(encode m (decode m w)).A i=w.A i:=by
   intro i
   change (if i<m then 1-w.R i-w.B (m-1)-delta w.R w.C i else 0)=w.A i
   by_cases hi:i<m
   · rw[if_pos hi,vertex_A_formula m hm w hn i hi]
   · rw[if_neg hi,(hn.2.2.1 i (by omega)).1]
 have hB:∀i,(encode m (decode m w)).B i=w.B i:=by
   intro i
   change (if i<m then w.B (m-1)+delta w.R w.C (i+1) else 0)=w.B i
   by_cases hi:i<m
   · rw[if_pos hi,vertex_B_formula m hm w hn i hi]
   · rw[if_neg hi,(hn.2.2.1 i (by omega)).2.1]
 cases w with
 |mk A B R C=>
   change EdgeData.mk (encode m (decode m ⟨A,B,R,C⟩)).A (encode m (decode m ⟨A,B,R,C⟩)).B R C=EdgeData.mk A B R C
   rw[funext hA,funext hB]
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def EdgePositive (m:Nat)(w:EdgeData K):Prop:=∀i,i<m→0<w.A i∧0<w.B i∧0<w.R i∧0<w.C i
theorem encode_positive (m:Nat)(v:Margins K)(hs:ChartSafe m v):EdgePositive m (encode m v):=by
 intro i hi
 have h1:=hs.1 i hi
 have h2:=hs.2.2.1 i hi
 have h3:=hs.2.2.2 i hi
 change 0<(if i<m then 1-v.R i-v.T-delta v.R v.C i else 0)∧
   0<(if i<m then v.T+delta v.R v.C (i+1) else 0)∧0<v.R i∧0<v.C i
 rw[if_pos hi,if_pos hi]
 grind
def EdgeClose (m:Nat)(u v:EdgeData K)(e:K):Prop:=
 ∀i,i<m→Bound e (v.A i-u.A i)∧Bound e (v.B i-u.B i)∧Bound e (v.R i-u.R i)∧Bound e (v.C i-u.C i)
theorem decode_close (m:Nat)(hm:0<m)(u v:EdgeData K)(e:K)(h:EdgeClose m u v e):
 MarginClose m (decode m u) (decode m v) e:=by
 refine ⟨(h (m-1) (by omega)).2.1,?_⟩
 intro i hi
 exact (h i hi).2.2
end KenyonEdgeCoordinates
#print axioms KenyonEdgeCoordinates.encode_vertex
#print axioms KenyonEdgeCoordinates.encode_decode
#print axioms KenyonEdgeCoordinates.decode_encode
#print axioms KenyonEdgeCoordinates.encode_positive

