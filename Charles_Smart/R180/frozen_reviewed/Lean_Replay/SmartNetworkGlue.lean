import SmartNetworkMinimax
namespace SmartNetworkGlue
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure Embedded (V d:Nat) where
 n:Nat
 m:Nat
 G:Network (K:=K) n m
 emb:Fin n→Fin V
 p:Fin n
 f:Fin n→Vec (K:=K) d
 center:Vec (K:=K) d
 E:K
 R:K
 B:K
def restrictMap {V d:Nat}(A:Embedded (K:=K) V d)(v:Fin V→Vec (K:=K) d):Fin A.n→Vec (K:=K) d:=
 fun i=>v (A.emb i)
def compatible {V d:Nat}(A:Embedded (K:=K) V d)(v:Fin V→Vec (K:=K) d):Prop:=
 ∀i,A.G.bdry i→restrictMap A v i=A.f i
def localBound {V d:Nat}(A:Embedded (K:=K) V d):Prop:=
 ∀v,(∀i,A.G.bdry i→v i=A.f i)→A.E+distSq (v A.p) A.center/A.R≤vectorEnergy A.G v
def familyEnergy {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)(v:Fin V→Vec (K:=K) d):K:=
 sumV (fun j=>a j*(A j).R*vectorEnergy (A j).G (restrictMap (A j) v))
def familyBudget {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K):K:=
 sumV (fun j=>a j*(A j).R*(A j).B)
theorem graph_union_lower {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (ha:∀j,0≤a j)(hR:∀j,0<(A j).R)(hL:∀j,localBound (A j))
 (p:Fin V)(hp:∀j,(A j).emb (A j).p=p)
 (v:Fin V→Vec (K:=K) d)(hv:∀j,compatible (A j) v):
 sumV (fun j=>a j*fball (A j).center (((A j).B-(A j).E)*(A j).R) (v p))≤familyEnergy A a v-familyBudget A a:=by
 unfold familyEnergy familyBudget
 rw[←sum_sub]
 apply sumV_mono
 intro j
 have hh:=hL j (restrictMap (A j) v) (hv j)
 have he:restrictMap (A j) v (A j).p=v p:=by unfold restrictMap;rw[hp j]
 rw[he] at hh
 have hcoef:=OrderedRing.mul_nonneg (ha j) (by have:=hR j;grind:0≤(A j).R)
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hh hcoef
 have hdiv:distSq (v p) (A j).center/(A j).R*(A j).R=distSq (v p) (A j).center:=by have:=hR j;grind
 unfold fball
 have hEq:a j*(A j).R*((A j).E+distSq (v p) (A j).center/(A j).R)=a j*(A j).R*(A j).E+a j*distSq (v p) (A j).center:=by
   calc
     _=a j*(A j).R*(A j).E+a j*(distSq (v p) (A j).center/(A j).R*(A j).R):=by grind
     _=_:=by rw[hdiv]
 rw[hEq] at hm
 grind
theorem combined_network_ball {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (ha:∀j,0≤a j)(hR:∀j,0<(A j).R)(hL:∀j,localBound (A j))
 (p:Fin V)(hp:∀j,(A j).emb (A j).p=p)
 (z:Vec (K:=K) d)
 (h:∃v,(∀j,compatible (A j) v)∧v p=z∧familyEnergy A a v≤familyBudget A a):
 sumV (fun j=>a j*fball (A j).center (((A j).B-(A j).E)*(A j).R) z)≤0:=by
 obtain ⟨v,hv,hp',hb⟩:=h
 have hh:=graph_union_lower A a ha hR hL p hp v hv
 rw[hp'] at hh
 grind
theorem combined_center_ball {V d n:Nat}(A:Fin n→Embedded (K:=K) V d)(a:Fin n→K)
 (ha:∀j,0≤a j)(hR:∀j,0<(A j).R)(hL:∀j,localBound (A j))
 (p:Fin V)(hp:∀j,(A j).emb (A j).p=p)
 (zstar z:Vec (K:=K) d)(eta:K)
 (hnorm:sumV a=1)(hc:∀k,sumV (fun j=>a j*(A j).center k)=zstar k)
 (hstar:sumV (fun j=>a j*fball (A j).center (((A j).B-(A j).E)*(A j).R) zstar)= -eta)
 (h:∃v,(∀j,compatible (A j) v)∧v p=z∧familyEnergy A a v≤familyBudget A a):
 Ball zstar eta z:=weighted_ball_contain a (fun j=>(A j).center) (fun j=>((A j).B-(A j).E)*(A j).R) zstar z eta hnorm hc hstar
   (combined_network_ball A a ha hR hL p hp z h)
#print axioms SmartNetworkGlue.combined_center_ball
end Field
end SmartNetworkGlue
