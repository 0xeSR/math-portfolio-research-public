import Std
namespace PeelingInterlace
open Lean.Grind
structure LayerDepth (X:Type) where
  layer:Nat→X→Prop
  depth:X→Nat
  member:∀i x,layer i x ↔ i<depth x
theorem interlaced_depth {X:Type} (A B:LayerDepth X)
    (AB:∀i x,A.layer (i+1) x→B.layer i x)
    (BA:∀i x,B.layer (i+1) x→A.layer i x) (x:X):
    A.depth x≤B.depth x+1 ∧ B.depth x≤A.depth x+1 :=by
  constructor
  · by_cases hn : A.depth x ≤ B.depth x+1
    · exact hn
    · exfalso
      have h:A.layer (B.depth x+1) x:=(A.member _ _).2 (by omega)
      have h':B.depth x<B.depth x:=(B.member _ _).1 (AB _ _ h)
      omega
  · by_cases hn : B.depth x ≤ A.depth x+1
    · exact hn
    · exfalso
      have h:B.layer (A.depth x+1) x:=(B.member _ _).2 (by omega)
      have h':A.depth x<A.depth x:=(A.member _ _).1 (BA _ _ h)
      omega
variable {K X:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
theorem estimate (d a b c e:K) (h1:-a≤d∧d≤a) (h2:-b≤c∧c≤b)
    (h3:-e≤d+c∧d+c≤e): -a-b-e≤d+c∧d+c≤a+b+e :=by grind
theorem three_errors (a b c u v w:K) (ha:-a≤u∧u≤a)
    (hb:-b≤v∧v≤b) (hc:-c≤w∧w≤c): -(a+b+c)≤u+v+w∧u+v+w≤a+b+c:=by grind
theorem dense_coupling_estimate (E oldDepth newDepth oldCenter newCenter B scale tol:K)
    (hs:0<scale)(ht:0<tol)
    (hE:E=newDepth-newCenter)
    (old:-(scale*tol/5)≤oldDepth-oldCenter∧oldDepth-oldCenter≤scale*tol/5)
    (couple:-(scale*tol/5)≤newDepth-oldDepth∧newDepth-oldDepth≤scale*tol/5)
    (bias:-(2*scale*tol/5)≤oldCenter-newCenter-scale*B∧oldCenter-newCenter-scale*B≤2*scale*tol/5):
    -scale*tol<E-scale*B∧E-scale*B<scale*tol:=by
  have P:0<scale*tol:=OrderedRing.mul_pos hs ht
  have Q:=three_errors (scale*tol/5) (scale*tol/5) (2*scale*tol/5)
    (oldDepth-oldCenter) (newDepth-oldDepth) (oldCenter-newCenter-scale*B) old couple bias
  grind
theorem disjoint_profile_spans (a b h r t:K) (_hb:0<b)(hh:0<h)
    (eqNear:r*a=t*b) (eqFar:r*0=t*h): r*a=0 ∧ t*b=0 ∧ t=0 :=by
  have ht:t=0:=by
    by_cases hn:t=0
    · exact hn
    · have hprod:t*h=0:=by grind
      have hnn:h≠0:=by grind
      have hm:t*h≠0:=by grind
      exact False.elim (hm hprod)
  grind
theorem all_profile_zero (P Q:X→K)(near far:X)(s t:K)
    (_hp:0<P near)(hq:0<Q far)(hz:P far=0)
    (same:∀x,s*P x=t*Q x): ∀x,s*P x=0:=by
  have hf:=same far
  rw [hz] at hf
  have ht:t=0:=by
    by_cases hn:t=0
    · exact hn
    · have hp:t*Q far=0:=by grind
      have hnz:t*Q far≠0:=by grind
      exact False.elim (hnz hp)
  intro x
  rw [same x,ht]
  grind
end PeelingInterlace
#print axioms PeelingInterlace.interlaced_depth
#print axioms PeelingInterlace.dense_coupling_estimate
#print axioms PeelingInterlace.all_profile_zero
