import LinearTraps
namespace TrapRetention
open Lean.Grind LinearTraps
variable {K X Ω:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
structure MetricData (K X:Type) [Field K] [LE K] where
 dist:X→X→K
 normNonneg:∀x y,0≤dist x y
 zero:∀x,dist x x=0
 sym:∀x y,dist x y=dist y x
 tri:∀x y z,dist x z≤dist x y+dist y z
structure Configuration (X:Type) where
 active:Nat→Prop
 level:Nat→Nat
 center:Nat→X
def retained (M:MetricData K X)(R:Nat→K)(P:Configuration X)(i:Nat):Prop:=
 P.active i∧∀j,P.active j→j≠i→P.level i≤P.level j→
 2*R (P.level i)+2*R (P.level j)<M.dist (P.center i) (P.center j)
theorem retained_disjoint (M:MetricData K X)(R:Nat→K)(P:Configuration X)(i j:Nat)
 (hi:retained M R P i)(hj:retained M R P j)(hne:i≠j):
 2*R (P.level i)+2*R (P.level j)<M.dist (P.center i) (P.center j):=by
 by_cases h:P.level i≤P.level j
 · exact hi.2 j hj.1 (Ne.symm hne) h
 · have hh:=hj.2 i hi.1 hne (by omega)
   rw[M.sym] at hh
   grind
theorem ball_disjoint (M:MetricData K X)(R:Nat→K)(P:Configuration X)(i j:Nat)
 (hi:retained M R P i)(hj:retained M R P j)(hne:i≠j)(x:X)
 (h: M.dist (P.center i) x≤2*R (P.level i)):
 2*R (P.level j)<M.dist (P.center j) x:=by
 have h1:=retained_disjoint M R P i j hi hj hne
 have h2:=M.tri (P.center i) x (P.center j)
 rw[M.sym x (P.center j)] at h2
 grind
def inWindow (M:MetricData K X)(P:Configuration X)(o:X)(L:K)(k i:Nat):Prop:=
 P.active i∧P.level i=k∧M.dist o (P.center i)<L/2
def hasRetained (M:MetricData K X)(R:Nat→K)(P:Configuration X)(o:X)(L:K)(k:Nat):Prop:=
 ∃i,inWindow M P o L k i∧retained M R P i
def noCenter (M:MetricData K X)(P:Configuration X)(o:X)(L:K)(k:Nat):Prop:=
 ∀i,¬inWindow M P o L k i
def spoiled (M:MetricData K X)(R:Nat→K)(P:Configuration X)(o:X)(L:K)(k:Nat):Prop:=
 ∃i j,inWindow M P o L k i∧P.active j∧j≠i∧P.level i≤P.level j∧
 M.dist (P.center i) (P.center j)≤2*R (P.level i)+2*R (P.level j)
theorem failed_retained (M:MetricData K X)(R:Nat→K)(P:Configuration X)(o:X)(L:K)(k:Nat)
 (h:¬hasRetained M R P o L k):noCenter M P o L k∨spoiled M R P o L k:=by
 classical
 by_cases hN:noCenter M P o L k
 · exact Or.inl hN
 · right
   have hI:∃i,inWindow M P o L k i:=by
     by_cases he:∃i,inWindow M P o L k i
     · exact he
     · exfalso
       apply hN
       intro i hi
       exact he ⟨i,hi⟩
   obtain ⟨i,hi⟩:=hI
   have hR:¬retained M R P i:=fun hR=>h ⟨i,hi,hR⟩
   have hh:∃j,P.active j∧j≠i∧P.level i≤P.level j∧
     M.dist (P.center i) (P.center j)≤2*R (P.level i)+2*R (P.level j):=by
     by_cases hJ:∃j,P.active j∧j≠i∧P.level i≤P.level j∧M.dist (P.center i) (P.center j)≤2*R (P.level i)+2*R (P.level j)
     · exact hJ
     · exfalso
       apply hR
       refine ⟨hi.1,?_⟩
       intro j hj hjn hjk
       by_cases hD:2*R (P.level i)+2*R (P.level j)<M.dist (P.center i) (P.center j)
       · exact hD
       · exact False.elim (hJ ⟨j,hj,hjn,hjk,by grind⟩)
   obtain ⟨j,hj,hn,hk,hD⟩:=hh
   exact ⟨i,j,hi,hj,hn,hk,hD⟩
def good (M:MetricData K X)(P:Configuration X)(o:X)(L:K)(k:Nat):Prop:=
 ∃i,P.active i∧P.level i=k∧L/4<M.dist o (P.center i)∧M.dist o (P.center i)<L/2∧
 ∀j,P.active j→P.level j=k→M.dist o (P.center j)<6*L→j=i
def noHigher (M:MetricData K X)(R:Nat→K)(P:Configuration X)(o:X)(L:K)(k:Nat):Prop:=
 ∀j,P.active j→k<P.level j→4*L+2*R (P.level j)<M.dist o (P.center j)
theorem isolated_good (M:MetricData K X)(R:Nat→K)(P:Configuration X)(o:X)(L:K)(k:Nat)
 (hL:0<L)(_hR:0<R k)(hSmall:2*R k≤L)
 (hg:good M P o L k)(hn:noHigher M R P o L k):
 ∃i,P.level i=k∧retained M R P i∧L/4<M.dist o (P.center i)∧M.dist o (P.center i)<L/2∧
 (∀j,P.active j→j≠i→k≤P.level j→4*L+2*R (P.level j)<M.dist o (P.center j)):=by
 obtain ⟨i,hi,hik,hl,hu,hUnique⟩:=hg
 have hIso:∀j,P.active j→j≠i→k≤P.level j→4*L+2*R (P.level j)<M.dist o (P.center j):=by
   intro j hj hne hlev
   by_cases he:k<P.level j
   · exact hn j hj he
   · have hEq:P.level j=k:=by omega
     rw[hEq]
     have h6:6*L≤M.dist o (P.center j):=by
       by_cases hs:M.dist o (P.center j)<6*L
       · exact False.elim (hne (hUnique j hj hEq hs))
       · grind
     grind
 refine ⟨i,hik,⟨hi,?_⟩,hl,hu,hIso⟩
 intro j hj hne hLev
 have hLev':k≤P.level j:=by omega
 have hA:=hIso j hj hne hLev'
 have hT:=M.tri o (P.center i) (P.center j)
 rw[hik]
 grind
theorem scaled_window (M:MetricData K X)(o z x:X)(R L:K)
 (hL:0<L)(_hR:0<R)(hSmall:2*R≤L)
 (hZ:M.dist o z<L/2)(hX:M.dist z x≤R):M.dist o x<2*L:=by
 have hT:=M.tri o z x
 grind
theorem annulus_region (M:MetricData K X)(o z x:X)(L:K)
 (hL:0<L)(hz:M.dist o z<L/2)(hx:M.dist z x≤L):M.dist o x<4*L:=by
 have h:=M.tri o z x
 grind
def eventually (p:Nat→Prop):Prop:=∃N,∀n≥N,p n
def often (p:Nat→Prop):Prop:=∀N,∃n≥N,p n
theorem eventually_and (p q:Nat→Prop)(h: eventually p)(h':eventually q):
 eventually (fun k=>p k∧q k):=by
 obtain ⟨n,hn⟩:=h
 obtain ⟨m,hm⟩:=h'
 exact ⟨max n m,fun k hk=>⟨hn k (by omega),hm k (by omega)⟩⟩
theorem often_and (p q:Nat→Prop)(h:often p)(h':eventually q):often (fun k=>p k∧q k):=by
 intro n
 obtain ⟨m,hm⟩:=h'
 obtain ⟨k,hk,h⟩:=h (max n m)
 exact ⟨k,by omega,h,hm k (by omega)⟩
structure ProbabilityData (K Ω:Type)[Field K][LE K][LT K] where
 prob:(Ω→Prop)→K
 AE:(Ω→Prop)→Prop
 aeMono:∀p q,(∀ω,p ω→q ω)→AE p→AE q
 aeAnd:∀p q,AE p→AE q→AE (fun ω=>p ω∧q ω)
 bc1:∀p:Nat→Ω→Prop,(∃C:K,∀n,sumN n (fun k=>prob (p k))≤C)→AE (fun ω=>eventually (fun k=>¬p k ω))
 independent:(Nat→Ω→Prop)→Prop
 bc2:∀p:Nat→Ω→Prop,independent p→(∃c:K,0<c∧∀k,c≤prob (p k))→AE (fun ω=>often (fun k=>p k ω))
theorem ae_retained (M:MetricData K X)(R L:Nat→K)(P:Ω→Configuration X)(o:X)(A:ProbabilityData K Ω)
 (hNo:∃C:K,∀n,sumN n (fun k=>A.prob (fun ω=>noCenter M (P ω) o (L k) k))≤C)
 (hBad:∃C:K,∀n,sumN n (fun k=>A.prob (fun ω=>spoiled M R (P ω) o (L k) k))≤C):
 A.AE (fun ω=>eventually (fun k=>hasRetained M R (P ω) o (L k) k)):=by
 have h1:=A.bc1 (fun k ω=>noCenter M (P ω) o (L k) k) hNo
 have h2:=A.bc1 (fun k ω=>spoiled M R (P ω) o (L k) k) hBad
 apply A.aeMono _ _ _ (A.aeAnd _ _ h1 h2)
 intro ω h
 obtain ⟨N,hN⟩:=eventually_and _ _ h.1 h.2
 refine ⟨N,?_⟩
 intro k hk
 classical
 by_cases hYes:hasRetained M R (P ω) o (L k) k
 · exact hYes
 · exfalso
   rcases failed_retained M R (P ω) o (L k) k hYes with hF|hF
   · exact (hN k hk).1 hF
   · exact (hN k hk).2 hF
theorem ae_isolated (M:MetricData K X)(R L:Nat→K)(P:Ω→Configuration X)(o:X)(A:ProbabilityData K Ω)
 (hL:∀k,0<L k)(hR:∀k,0<R k)(hSmall:∀k,2*R k≤L k)
 (hInd:A.independent (fun k ω=>good M (P ω) o (L k) k))
 (hGood:∃c:K,0<c∧∀k,c≤A.prob (fun ω=>good M (P ω) o (L k) k))
 (hHigher:∃C:K,∀n,sumN n (fun k=>A.prob (fun ω=>¬noHigher M R (P ω) o (L k) k))≤C):
 A.AE (fun ω=>often (fun k=>∃i,(P ω).level i=k∧retained M R (P ω) i∧
 L k/4<M.dist o ((P ω).center i)∧M.dist o ((P ω).center i)<L k/2∧
 (∀j,(P ω).active j→j≠i→k≤(P ω).level j→4*L k+2*R ((P ω).level j)<M.dist o ((P ω).center j)))):=by
 have h1:=A.bc2 (fun k ω=>good M (P ω) o (L k) k) hInd hGood
 have h2:=A.bc1 (fun k ω=>¬noHigher M R (P ω) o (L k) k) hHigher
 apply A.aeMono _ _ _ (A.aeAnd _ _ h1 h2)
 intro ω h
 obtain ⟨N,hN⟩:=h.2
 have hN':eventually (fun k=>noHigher M R (P ω) o (L k) k):=⟨N,fun k hk=>by
   classical
   exact Classical.byContradiction (hN k hk)⟩
 have hBoth:=often_and _ _ h.1 hN'
 intro n
 obtain ⟨k,hk,hG,hH⟩:=hBoth n
 exact ⟨k,hk,isolated_good M R (P ω) o (L k) k (hL k) (hR k) (hSmall k) hG hH⟩
end TrapRetention
#print axioms TrapRetention.retained_disjoint
#print axioms TrapRetention.failed_retained
#print axioms TrapRetention.isolated_good
#print axioms TrapRetention.ae_retained
#print axioms TrapRetention.ae_isolated

