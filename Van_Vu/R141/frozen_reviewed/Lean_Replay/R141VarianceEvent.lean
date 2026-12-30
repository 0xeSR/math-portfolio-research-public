import R141CrossIncrement
namespace R141VarianceEvent
open Lean.Grind R141Admissible R141L2 R141Stein R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem event_mean_lower {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f)
 (S:Ω→Prop)(hS:P.valid (indicator S))(a b:K)(ha:0≤a)
 (hP:b≤P.E (indicator S))(hpos:∀ω,0≤f ω)(he:∀ω,S ω→a≤f ω):
 a*b≤P.E f:=by
 have hpoint:∀ω,a*indicator S ω≤f ω:=by
   intro ω;by_cases h:S ω
   · rw[ind_eq_one _ _ h];have hh:=he ω h;grind
   · rw[ind_eq_zero _ _ h];have hh:=hpos ω;grind
 have h:=P.monotone _ _ (P.scale a _ hS) hf hpoint
 rw[P.linear_scale _ _ hS] at h
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hP ha
 grind
theorem disjoint_mean_square_lower {X:Type}(V:Volume X K){n:Nat}
 (S:Fin n→X→Prop)(hS:∀i,V.valid (indicator (S i)))
 (hdis:∀i j x,i≠j→S i x→¬S j x)
 (m:X→K)(hm:V.valid m)(a b:K)(ha:0≤a)
 (hbound:∀i x,S i x→a≤m x)(hvol:∀i,b≤vol V (S i)):
 (n:K)*(a*a*b)≤V.I (fun x=>m x*m x):=by
 let F:Fin n→X→K:=fun i x=>(a*a)*indicator (S i) x
 have hF:∀i,V.valid (F i):=fun i=>V.scale _ _ (hS i)
 have hpoint:∀x,sumV (fun i=>F i x)≤m x*m x:=by
   intro x
   by_cases h:∃i,S i x
   · obtain ⟨i,hi⟩:=h
     have hsum:=sum_ind_disjoint (K:=K) S (fun _=>True) x (fun _ _=>True.intro) (fun i j hij hi=>hdis i j x hij hi)
     rw[ind_eq_one _ _ True.intro] at hsum
     have hsum2:=OrderedRing.mul_le_mul_of_nonneg_left hsum (sq_nonneg a)
     unfold sq at hsum2
     unfold F
     rw[sumV_scale]
     have h1:=hbound i x hi
     have hm0:0≤m x:=by grind
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 ha
     have h3:=OrderedRing.mul_le_mul_of_nonneg_right h1 hm0
     grind
   · have hzero:(fun i=>F i x)=fun _:Fin n=>(0:K):=by
       funext i;unfold F
       rw[ind_eq_zero _ _ (fun hs=>h ⟨i,hs⟩)];grind
     rw[hzero,sum_zero]
     exact sq_nonneg (m x)
 have hi:=V.monotone _ _ (finite_sum_valid V.toDomain F hF) (V.mul _ _ hm hm) hpoint
 rw[finite_sum_integral V F hF] at hi
 have heq:(fun i=>V.I (F i))=(fun i=>(a*a)*vol V (S i)):=by
   funext i;unfold F vol;exact V.linear_scale _ _ (hS i)
 rw[heq] at hi
 have hsum:=sum_le (fun _:Fin n=>a*a*b) (fun i=>a*a*vol V (S i))
   (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hvol i) (sq_nonneg a))
 rw[sum_const] at hsum
 grind
-- Literal matching lower variance estimate under Poisson covariance lower
-- bound and the geometric/probability event hypotheses, not their realization.
theorem matching_variance_event_lower {Ω X:Type}
 (P:Expectation Ω K)(V:Volume X K){n:Nat}
 (S:Fin n→X→Prop)(hS:∀i,V.valid (indicator (S i)))
 (hdis:∀i j x,i≠j→S i x→¬S j x)
 (D:X→Ω→K)(hD:∀x,P.valid (D x))(hpos:∀x ω,0≤D x ω)
 (E:Fin n→Ω→Prop)(hE:∀i,P.valid (indicator (E i)))
 (a b c:K)(ha:0≤a)(hb:0≤b)
 (hP:∀i,b≤P.E (indicator (E i)))
 (hEvent:∀i x ω,S i x→E i ω→a≤D x ω)
 (hvol:∀i,c≤vol V (S i))
 (hvalid:V.valid (fun x=>P.E (D x)))
 (variance:K)(hvar:V.I (fun x=>P.E (D x)*P.E (D x))≤variance):
 (n:K)*((a*b)*(a*b)*c)≤variance:=by
 have hmean:∀i x,S i x→a*b≤P.E (D x):=by
   intro i x hx
   exact event_mean_lower P (D x) (hD x) (E i) (hE i) a b ha (hP i) (hpos x) (fun ω=>hEvent i x ω hx)
 have h:=disjoint_mean_square_lower V S hS hdis _ hvalid (a*b) c (OrderedRing.mul_nonneg ha hb) hmean hvol
 grind
end R141VarianceEvent
#print axioms R141VarianceEvent.event_mean_lower
#print axioms R141VarianceEvent.disjoint_mean_square_lower
#print axioms R141VarianceEvent.matching_variance_event_lower
