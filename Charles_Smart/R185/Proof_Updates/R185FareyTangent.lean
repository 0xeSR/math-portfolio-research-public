import Std
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R185FareyTangent
open Lean.Grind
abbrev Dir:=Nat×Nat
def dadd (p q:Dir):Dir:=(p.1+q.1,p.2+q.2)
def denom (p:Dir):Nat:=p.1+p.2
def Adj (p q:Dir):Prop:=p.1*q.2=p.2*q.1+1
theorem adj_left (p q:Dir)(h:Adj p q):Adj p (dadd p q):=by
 unfold Adj dadd at *
 simp only[Nat.mul_add]
 rw[Nat.mul_comm p.2 p.1]
 omega
theorem adj_right (p q:Dir)(h:Adj p q):Adj (dadd p q) q:=by
 unfold Adj dadd at *
 simp only[Nat.add_mul]
 rw[Nat.mul_comm q.2 q.1]
 omega
theorem adj_den_pos (p q:Dir)(h:Adj p q):0<denom p∧0<denom q:=by
 unfold Adj denom at *
 constructor
 · by_cases hh:0<p.1+p.2
   · exact hh
   · have h1:p.1=0:=by omega
     have h2:p.2=0:=by omega
     rw[h1,h2] at h
     omega
 · by_cases hh:0<q.1+q.2
   · exact hh
   · have h1:q.1=0:=by omega
     have h2:q.2=0:=by omega
     rw[h1,h2] at h
     omega
theorem adj_farey_identity (p q:Dir)(h:Adj p q):q.2*denom p=p.2*denom q+1:=by
 unfold Adj denom at *
 simp only[Nat.mul_add]
 rw[Nat.mul_comm q.2 p.1,Nat.mul_comm q.2 p.2,Nat.mul_comm p.2 q.1] at *
 omega
theorem denom_add (p q:Dir):denom (dadd p q)=denom p+denom q:=by unfold denom dadd;omega
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K:=Semiring.natCast
def ratio (p:Dir):K:=(p.2:K)/(denom p:K)
theorem nat_pos (n:Nat)(h:0<n):(0:K)<(n:K):=by
 cases n with
 |zero=>omega
 |succ k=>
   rw[Semiring.natCast_succ]
   have h0:(0:K)≤(k:K):=OrderedRing.natCast_nonneg
   grind
theorem adj_ratio_lt (p q:Dir)(h:Adj p q):ratio (K:=K) p<ratio q:=by
 obtain ⟨hp,hq⟩:=adj_den_pos p q h
 have hpF:(0:K)<(denom p:K):=nat_pos _ hp
 have hqF:(0:K)<(denom q:K):=nat_pos _ hq
 have he:=congrArg (fun n:Nat=>(n:K)) (adj_farey_identity p q h)
 rw[Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_one] at he
 have hDen:(0:K)<(denom p:K)*(denom q:K):=OrderedRing.mul_pos hpF hqF
 have hInv:0<((denom p:K)*(denom q:K))⁻¹:=by
   by_cases h0:0<((denom p:K)*(denom q:K))⁻¹
   · exact h0
   · have hM:=OrderedRing.mul_le_mul_of_nonneg_left (show ((denom p:K)*(denom q:K))⁻¹≤0 by grind) (show 0≤(denom p:K)*(denom q:K) by grind)
     grind
 have hlt:(p.2:K)*(denom q:K)<(q.2:K)*(denom p:K):=by grind
 have hM:=OrderedRing.mul_lt_mul_of_pos_right hlt hInv
 have hCancel (a b c:K)(hb:b≠0)(hc:c≠0):a*b*(c*b)⁻¹=a/c:=by grind
 have hLeft:(p.2:K)*(denom q:K)*((denom p:K)*(denom q:K))⁻¹=(p.2:K)/(denom p:K):=hCancel _ _ _ (by grind) (by grind)
 have hRight:(q.2:K)*(denom p:K)*((denom p:K)*(denom q:K))⁻¹=(q.2:K)/(denom q:K):=by
   rw[show (denom p:K)*(denom q:K)=(denom q:K)*(denom p:K) by grind]
   exact hCancel _ _ _ (by grind) (by grind)
 rw[hLeft,hRight] at hM
 exact hM
theorem mediant_strict (p q:Dir)(h:Adj p q):ratio (K:=K) p<ratio (dadd p q)∧ratio (K:=K) (dadd p q)<ratio q:=
 ⟨adj_ratio_lt p _ (adj_left p q h),adj_ratio_lt _ q (adj_right p q h)⟩
def stepCols (b:Bool)(pq:Dir×Dir):Dir×Dir:=if b then (dadd pq.1 pq.2,pq.2) else (pq.1,dadd pq.1 pq.2)
def stepParam (b:Bool)(uv:K×K):K×K:=if b then ((uv.1+uv.2)/2,uv.2) else (uv.1,(uv.1+uv.2)/2)
def QRule (Q:K→K):Prop:=
 Q 0=0∧Q 1=1∧∀p q,Adj p q→Q (ratio (dadd p q))=(Q (ratio p)+Q (ratio q))/2
def Match (Q:K→K)(pq:Dir×Dir)(uv:K×K):Prop:=
 Adj pq.1 pq.2∧Q (ratio pq.1)=uv.1∧Q (ratio pq.2)=uv.2
theorem step_match (Q:K→K)(hQ:QRule Q)(b:Bool)(pq:Dir×Dir)(uv:K×K)(h:Match Q pq uv):
 Match Q (stepCols b pq) (stepParam b uv):=by
 cases b
 · change Adj pq.1 (dadd pq.1 pq.2)∧Q (ratio pq.1)=uv.1∧Q (ratio (dadd pq.1 pq.2))=(uv.1+uv.2)/2
   exact ⟨adj_left _ _ h.1,h.2.1,by rw[hQ.2.2 _ _ h.1,h.2.1,h.2.2]⟩
 · change Adj (dadd pq.1 pq.2) pq.2∧Q (ratio (dadd pq.1 pq.2))=(uv.1+uv.2)/2∧Q (ratio pq.2)=uv.2
   exact ⟨adj_right _ _ h.1,by rw[hQ.2.2 _ _ h.1,h.2.1,h.2.2],h.2.2⟩
def cols (w:List Bool)(pq:Dir×Dir):Dir×Dir:=w.foldl (fun x b=>stepCols b x) pq
def params (w:List Bool)(uv:K×K):K×K:=w.foldl (fun x b=>stepParam b x) uv
theorem word_match (Q:K→K)(hQ:QRule Q)(w:List Bool)(pq:Dir×Dir)(uv:K×K)(h:Match Q pq uv):
 Match Q (cols w pq) (params w uv):=by
 induction w generalizing pq uv with
 |nil=>exact h
 |cons b w ih=>exact ih _ _ (step_match Q hQ b pq uv h)
theorem root_match (Q:K→K)(hQ:QRule Q):Match Q ((1,0),(0,1)) (0,1):=by
 unfold Match Adj ratio denom
 constructor
 · decide
 · have h0:((0:Nat):K)=0:=Semiring.natCast_zero
   have h1:((1:Nat):K)=1:=Semiring.natCast_one
   simp only[Nat.add_zero,Nat.zero_add,h0,h1]
   constructor
   · have he:(0:K)/1=0:=by grind
     rw[he,hQ.1]
   · have he:(1:K)/1=1:=by grind
     rw[he,hQ.2.1]
theorem all_dyadic_tangent_labels (Q:K→K)(hQ:QRule Q)(w:List Bool):
 let pq:=cols w ((1,0),(0,1))
 let uv:=params w (0,1)
 Adj pq.1 pq.2∧Q (ratio pq.1)=uv.1∧Q (ratio pq.2)=uv.2∧
 Q (ratio (dadd pq.1 pq.2))=(uv.1+uv.2)/2:=by
 dsimp only
 have h:=word_match Q hQ w _ _ (root_match Q hQ)
 exact ⟨h.1,h.2.1,h.2.2,by rw[hQ.2.2 _ _ h.1,h.2.1,h.2.2]⟩
#print axioms adj_left
#print axioms adj_right
#print axioms adj_den_pos
#print axioms adj_farey_identity
#print axioms denom_add
#print axioms adj_ratio_lt
#print axioms mediant_strict
#print axioms step_match
#print axioms word_match
#print axioms root_match
#print axioms all_dyadic_tangent_labels
theorem adj_ratio_gap (p q:Dir)(h:Adj p q):
 ratio (K:=K) q-ratio p=1/((denom p:K)*(denom q:K)):=by
 obtain ⟨hp,hq⟩:=adj_den_pos p q h
 have hpF:(0:K)<(denom p:K):=nat_pos _ hp
 have hqF:(0:K)<(denom q:K):=nat_pos _ hq
 have he:=congrArg (fun n:Nat=>(n:K)) (adj_farey_identity p q h)
 rw[Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_one] at he
 have hCancel (x y a b:K)(ha:a≠0)(hb:b≠0)(h:x*a=y*b+1):x/b-y/a=1/(a*b):=by grind
 unfold ratio
 exact hCancel _ _ _ _ (by grind) (by grind) he
theorem step_adj (b:Bool)(pq:Dir×Dir)(h:Adj pq.1 pq.2):Adj (stepCols b pq).1 (stepCols b pq).2:=by
 cases b
 · exact adj_left _ _ h
 · exact adj_right _ _ h
theorem step_den_sum (b:Bool)(pq:Dir×Dir)(h:Adj pq.1 pq.2):
 denom pq.1+denom pq.2+1≤denom (stepCols b pq).1+denom (stepCols b pq).2:=by
 obtain ⟨hp,hq⟩:=adj_den_pos _ _ h
 cases b
 · change _≤denom pq.1+denom (dadd pq.1 pq.2)
   rw[denom_add]
   omega
 · change _≤denom (dadd pq.1 pq.2)+denom pq.2
   rw[denom_add]
   omega
theorem cols_adj (w:List Bool)(pq:Dir×Dir)(h:Adj pq.1 pq.2):
 Adj (cols w pq).1 (cols w pq).2:=by
 induction w generalizing pq with
 |nil=>exact h
 |cons b w ih=>exact ih _ (step_adj b pq h)
theorem cols_den_sum (w:List Bool)(pq:Dir×Dir)(h:Adj pq.1 pq.2):
 denom pq.1+denom pq.2+w.length≤denom (cols w pq).1+denom (cols w pq).2:=by
 induction w generalizing pq with
 |nil=>exact Nat.le_refl _
 |cons b w ih=>
   have h1:=step_den_sum b pq h
   have h2:=ih (stepCols b pq) (step_adj b pq h)
   change _≤denom (cols w (stepCols b pq)).1+denom (cols w (stepCols b pq)).2
   simp only[List.length_cons]
   omega
theorem cols_den_product (w:List Bool):
 let pq:=cols w ((1,0),(0,1))
 w.length+1≤denom pq.1*denom pq.2:=by
 dsimp only
 let pq:=cols w ((1,0),(0,1))
 have hAdj:=cols_adj w ((1,0),(0,1)) (by unfold Adj;decide : Adj (1,0) (0,1))
 have hSum:=cols_den_sum w ((1,0),(0,1)) (by unfold Adj;decide : Adj (1,0) (0,1))
 change 2+w.length≤denom pq.1+denom pq.2 at hSum
 change Adj pq.1 pq.2 at hAdj
 obtain ⟨hp,hq⟩:=adj_den_pos _ _ hAdj
 have hProd (a b:Nat)(ha:0<a)(hb:0<b):a+b≤a*b+1:=by
   obtain ⟨u,hu⟩:∃u,a=u+1:=⟨a-1,by omega⟩
   obtain ⟨v,hv⟩:∃v,b=v+1:=⟨b-1,by omega⟩
   rw[hu,hv,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
   omega
 have h:=hProd _ _ hp hq
 change w.length+1≤denom pq.1*denom pq.2
 omega
#print axioms adj_ratio_gap
#print axioms step_adj
#print axioms step_den_sum
#print axioms cols_adj
#print axioms cols_den_sum
#print axioms cols_den_product
end R185FareyTangent
