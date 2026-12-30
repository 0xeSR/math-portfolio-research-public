import SmartNetworkDense
namespace SmartNetworkSegments
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
noncomputable def distance {n:Nat}(x y:Vec (K:=K) n):K:=Classical.choose (complete_square_root (distSq x y) (distSq_nonneg x y))
theorem distance_spec {n:Nat}(x y:Vec (K:=K) n):0≤distance x y∧distance x y*distance x y=distSq x y:=
 Classical.choose_spec (complete_square_root (distSq x y) (distSq_nonneg x y))
omit [CompleteOrder K] in
theorem positive_square_unique (a b:K)(ha:0≤a)(hb:0≤b)(h:a*a=b*b):a=b:=by
 have h1:=sq_le_sign a b hb (by grind)
 have h2:=sq_le_sign b a ha (by grind)
 grind
theorem distance_symm {n:Nat}(x y:Vec (K:=K) n):distance x y=distance y x:=by
 apply positive_square_unique _ _ (distance_spec x y).1 (distance_spec y x).1
 rw[(distance_spec x y).2,(distance_spec y x).2,distSymm]
theorem distance_self {n:Nat}(x:Vec (K:=K) n):distance x x=0:=by
 apply positive_square_unique _ _ (distance_spec x x).1 (by grind)
 rw[(distance_spec x x).2,distSq_same];grind
theorem distance_le_iff {n:Nat}(x y:Vec (K:=K) n)(t:K)(ht:0≤t):distance x y≤t↔distSq x y≤t*t:=by
 constructor
 · intro h
   rw[←(distance_spec x y).2]
   exact square_mono _ _ (distance_spec x y).1 h
 · intro h
   rw[←(distance_spec x y).2] at h
   exact sq_le_sign _ _ ht h
theorem distance_triangle {n:Nat}(x y z:Vec (K:=K) n):distance x z≤distance x y+distance y z:=by
 let u:=subV x y
 let v:=subV y z
 let a:=distance x y
 let b:=distance y z
 have ha:0≤a:=(distance_spec x y).1
 have hb:0≤b:=(distance_spec y z).1
 have ha2:a*a=norm2 u:=(distance_spec x y).2
 have hb2:b*b=norm2 v:=(distance_spec y z).2
 have hcs:=cauchy_square u v
 rw[←ha2,←hb2] at hcs
 have hab:=OrderedRing.mul_nonneg ha hb
 have hEq:a*a*(b*b)=(a*b)*(a*b):=by grind
 rw[hEq] at hcs
 have hdot:dot u v≤a*b:=sq_le_sign _ _ hab hcs
 have he:addV u v=subV x z:=by funext i;change (x i-y i)+(y i-z i)=x i-z i;grind
 have hnorm:=norm_add u v
 rw[he,←dist_norm,←ha2,←hb2] at hnorm
 apply (distance_le_iff x z (a+b) (by grind)).mpr
 grind
theorem distance_line {n:Nat}(x y:Vec (K:=K) n)(s t:K)(h:s≤t):
 distance (linePath x y s) (linePath x y t)=(t-s)*distance x y:=by
 have hn:=OrderedRing.mul_nonneg (by grind:0≤t-s) (distance_spec x y).1
 apply positive_square_unique _ _ (distance_spec _ _).1 hn
 rw[(distance_spec _ _).2,SmartNetworkRigidReverse.line_dist,←(distance_spec x y).2]
 grind
def SegmentInterior {n:Nat}(U:Vec (K:=K) n→Prop)(x y:Vec (K:=K) n):Prop:=
 ∀t:K,0<t→t<1→U (linePath x y t)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K] in
theorem line_reverse {n:Nat}(x y:Vec (K:=K) n)(t:K):linePath y x t=linePath x y (1-t):=by
 funext i;unfold linePath;grind
omit [CompleteOrder K] in
theorem segment_reverse {n:Nat}(U:Vec (K:=K) n→Prop)(x y:Vec (K:=K) n)(h:SegmentInterior U x y):SegmentInterior U y x:=by
 intro t ht0 ht1
 rw[line_reverse]
 exact h (1-t) (by grind) (by grind)
theorem left_anchor {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (x y:Vec (K:=K) n)(hx:Closure U x)(t:K)(ht0:0<t)(_ht1:t<1)(hout:¬U (linePath x y t)):
 ∃a:K,0≤a∧a≤t∧Boundary U (linePath x y a)∧(a=0∨SegmentInterior U x (linePath x y a)):=by
 classical
 by_cases hux:U x
 · obtain ⟨b,hb0,hb1,hbd,hseg⟩:=first_exit U hOpen x (linePath x y t) hux hout
   let a:=t*b
   have ha0:0<a:=OrderedRing.mul_pos ht0 hb0
   have hat:t*b≤t:=by have:=OrderedRing.mul_le_mul_of_nonneg_left hb1 (by grind:0≤t);grind
   refine ⟨a,by unfold a;grind,hat,?_,Or.inr ?_⟩
   · rw[line_reparam] at hbd
     exact hbd
   · intro s hs0 hs1
     unfold a
     rw[line_reparam]
     have hs:=OrderedRing.mul_pos hb0 hs0
     have hs':=OrderedRing.mul_lt_mul_of_pos_left hs1 hb0
     have h:=hseg (b*s) (by grind) (by grind)
     rw[line_reparam] at h
     have he:t*b*s=t*(b*s):=by grind
     rw[he]
     exact h
 · refine ⟨0,by grind,by grind,?_,Or.inl rfl⟩
   rw[SmartNetworkRigidReverse.line_zero];exact ⟨hx,hux⟩
theorem segment_bridge {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)(x y:Vec (K:=K) n)(hx:Closure U x)(hy:Closure U y)
 (hnot:¬SegmentInterior U x y):
 ∃a b:K,0≤a∧a≤b∧b≤1∧Boundary U (linePath x y a)∧Boundary U (linePath x y b)∧
 (a=0∨SegmentInterior U x (linePath x y a))∧(b=1∨SegmentInterior U (linePath x y b) y):=by
 classical
 have he:∃t:K,0<t∧t<1∧¬U (linePath x y t):=by
   by_cases h:∃t:K,0<t∧t<1∧¬U (linePath x y t)
   · exact h
   · exfalso;apply hnot;intro t ht0 ht1
     by_cases hh:U (linePath x y t)
     · exact hh
     · exact False.elim (h ⟨t,ht0,ht1,hh⟩)
 obtain ⟨t,ht0,ht1,hout⟩:=he
 obtain ⟨a,ha,hat,hba,hsa⟩:=left_anchor U hOpen x y hx t ht0 ht1 hout
 have hout':¬U (linePath y x (1-t)):=by
   rw[line_reverse]
   have he:1-(1-t)=t:=by grind
   rw[he]
   exact hout
 obtain ⟨r,hr,hrt,hbr,hsr⟩:=left_anchor U hOpen y x hy (1-t) (by grind) (by grind) hout'
 let b:=1-r
 have hb:t≤b:=by unfold b;grind
 have hb1:b≤1:=by unfold b;grind
 refine ⟨a,b,ha,by grind,hb1,hba,?_,hsa,?_⟩
 · rw[line_reverse] at hbr
   exact hbr
 · obtain he|hs:=hsr
   · left;unfold b;grind
   · right
     rw[line_reverse] at hs
     exact segment_reverse _ _ _ hs
#print axioms SmartNetworkSegments.segment_bridge
theorem finite_pair_segment_witness {n d:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)(x y:Vec (K:=K) n)(hx:Closure U x)(hy:Closure U y)
 (ell:Vec (K:=K) n→Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hell:∀u v,Closure U u→Closure U v→SegmentInterior U u v→0≤ell u v∧ell u v≤L*distance u v)
 (phi:Vec (K:=K) n→Vec (K:=K) d)(hphi:GlobalLip (Boundary U) phi L):
 ∃E:List (Vec (K:=K) n×Vec (K:=K) n),
 (∀e,e∈E→Closure U e.1∧Closure U e.2∧SegmentInterior U e.1 e.2)∧
 ∀f:Vec (K:=K) n→Vec (K:=K) d,(∀z,Boundary U z→f z=phi z)→
 (∀e,e∈E→distSq (f e.1) (f e.2)≤ell e.1 e.2*ell e.1 e.2)→
 distSq (f x) (f y)≤L*L*distSq x y∧(SegmentInterior U x y→distSq (f x) (f y)≤ell x y*ell x y):=by
 classical
 by_cases hs:SegmentInterior U x y
 · refine ⟨[(x,y)],?_,?_⟩
   · intro e he
     have heq:e=(x,y):=by simpa using he
     subst e;exact ⟨hx,hy,hs⟩
   · intro f hf hE
     have hb:=hE (x,y) (by simp)
     have hEll:=hell x y hx hy hs
     have hn:=distance_spec x y
     have hh:=square_mono (ell x y) (L*distance x y) hEll.1 hEll.2
     have heq:(L*distance x y)*(L*distance x y)=L*L*distSq x y:=by rw[←hn.2];grind
     rw[heq] at hh
     exact ⟨by change distSq (f x) (f y)≤ell x y*ell x y at hb;grind,fun _=>hb⟩
 · obtain ⟨a,b,ha,hab,hb,hba,hbb,hsa,hsb⟩:=segment_bridge U hOpen x y hx hy hs
   let p:=linePath x y a
   let q:=linePath x y b
   let E:List (Vec (K:=K) n×Vec (K:=K) n):=(if a=0 then [] else [(x,p)])++(if b=1 then [] else [(q,y)])
   have hp:Boundary U p:=hba
   have hq:Boundary U q:=hbb
   refine ⟨E,?_,?_⟩
   · intro e he
     unfold E at he
     obtain he|he:=List.mem_append.mp he
     · by_cases h:a=0
       · simp[h] at he
       · have heq:e=(x,p):=by simpa[h] using he
         subst e;exact ⟨hx,hp.1,hsa.resolve_left h⟩
     · by_cases h:b=1
       · simp[h] at he
       · have heq:e=(q,y):=by simpa[h] using he
         subst e;exact ⟨hq.1,hy,hsb.resolve_left h⟩
   · intro f hf hE
     have hleft:distance (f x) (f p)≤L*a*distance x y:=by
       by_cases h:a=0
       · unfold p;rw[h,SmartNetworkRigidReverse.line_zero,distance_self];grind
       · have hm:(x,p)∈E:=by unfold E;apply List.mem_append.mpr;left;simp[h]
         have he:=hE (x,p) hm
         have hEll:=hell x p hx hp.1 (hsa.resolve_left h)
         have hd:distance (f x) (f p)≤ell x p:=(distance_le_iff _ _ _ hEll.1).mpr he
         have hDist:distance x p=a*distance x y:=by
           have hh:=distance_line x y 0 a ha
           rw[SmartNetworkRigidReverse.line_zero] at hh
           change distance x p=(a-0)*distance x y at hh
           grind
         rw[hDist] at hEll
         grind
     have hright:distance (f q) (f y)≤L*(1-b)*distance x y:=by
       by_cases h:b=1
       · unfold q;rw[h,SmartNetworkRigidReverse.line_one,distance_self];grind
       · have hm:(q,y)∈E:=by unfold E;apply List.mem_append.mpr;right;simp[h]
         have he:=hE (q,y) hm
         have hEll:=hell q y hq.1 hy (hsb.resolve_left h)
         have hd:distance (f q) (f y)≤ell q y:=(distance_le_iff _ _ _ hEll.1).mpr he
         have hDist:distance q y=(1-b)*distance x y:=by
           have hh:=distance_line x y b 1 hb
           rw[SmartNetworkRigidReverse.line_one] at hh
           exact hh
         rw[hDist] at hEll
         grind
     have hmid:distance (f p) (f q)≤L*(b-a)*distance x y:=by
       rw[hf p hp,hf q hq]
       have hdist:distance p q=(b-a)*distance x y:=distance_line x y a b hab
       have h:=hphi p q hp hq
       have heq:distSq p q=distance p q*distance p q:=(distance_spec _ _).2.symm
       rw[heq] at h
       have hn:=distance_spec p q
       have hbound:distance (phi p) (phi q)≤L*distance p q:=
         (distance_le_iff _ _ _ (OrderedRing.mul_nonneg hL hn.1)).mpr (by grind)
       rw[hdist] at hbound;grind
     have htri1:=distance_triangle (f x) (f p) (f y)
     have htri2:=distance_triangle (f p) (f q) (f y)
     have hdist:distance (f x) (f y)≤L*distance x y:=by grind
     have hsquare:=square_mono _ _ (distance_spec (f x) (f y)).1 hdist
     rw[(distance_spec (f x) (f y)).2] at hsquare
     have hn:=distance_spec x y
     have heq:(L*distance x y)*(L*distance x y)=L*L*distSq x y:=by rw[←hn.2];grind
     rw[heq] at hsquare
     exact ⟨hsquare,fun h=>False.elim (hs h)⟩
#print axioms SmartNetworkSegments.finite_pair_segment_witness
end Field
end SmartNetworkSegments
