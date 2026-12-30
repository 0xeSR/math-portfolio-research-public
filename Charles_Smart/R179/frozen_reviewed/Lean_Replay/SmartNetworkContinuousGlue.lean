import SmartNetworkIntegralSymm
namespace SmartNetworkContinuousGlue
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
def RelativeContinuous {n:Nat}(X:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K):Prop:=
 ∀x,X x→∀e:K,0<e→∃r:K,0<r∧∀y,X y→distSq y x<r*r→Near (f x) (f y) e
theorem distance_lt_sq_iff {n:Nat}(x y:Vec (K:=K) n)(r:K)(hr:0<r):
 distance x y<r↔distSq x y<r*r:=by
 have hd:=distance_spec x y
 constructor
 · intro h
   have hp:=OrderedRing.mul_pos (by grind:0<r-distance x y) (by grind:0<r+distance x y)
   grind
 · intro h
   by_cases h':distance x y<r
   · exact h'
   · have hp:=OrderedRing.mul_nonneg (by grind:0≤distance x y-r) (by grind:0≤distance x y+r)
     grind
omit [CompleteOrder K] in
theorem vnear_distSq_small {n:Nat}(x y:Vec (K:=K) n)(r:K)(hr:0<r):
 ∃δ:K,0<δ∧(VNear x y δ→distSq x y<r*r):=by
 let S:=sumV (fun _:Fin n=>(1:K))
 have hS:0≤S:=sumV_nonneg _ (fun _=>by grind)
 let δ:=r/(2*(S+1))
 have hδ:0<δ:=positive_div _ _ hr (by grind)
 refine ⟨δ,hδ,?_⟩
 intro h
 have hsum:distSq x y≤δ*δ*S:=by
   unfold distSq S
   rw[←sumV_mul_left]
   apply sumV_mono
   intro i
   have hh:=h i
   unfold Near at hh
   have hp:=OrderedRing.mul_pos (by grind:0<δ-(y i-x i)) (by grind:0<δ+(y i-x i))
   grind
 have heq:δ*(2*(S+1))=r:=by unfold δ;grind
 have h1:δ*S≥0:=OrderedRing.mul_nonneg (by grind) hS
 have h2:δ*(S+1)>0:=OrderedRing.mul_pos hδ (by grind)
 have h3:δ*δ*S<r*r:=by
   have h4:δ*S<r:=by grind
   have hd:δ<r:=by grind
   have hmul:=OrderedRing.mul_lt_mul_of_pos_left h4 hδ
   have hh:=OrderedRing.mul_lt_mul_of_pos_right hd hr
   grind
 grind
theorem closure_contains_limit {n:Nat}(U:Vec (K:=K) n→Prop)(x:Vec (K:=K) n)(a:Vec (K:=K) n)(ha:Closure U a)
 (r:K)(hr:0<r)(hclose:distance a x<r/2):∃y,U y∧distSq y x<r*r:=by
 obtain ⟨y,hy,hya⟩:=ha (r/2) (by grind)
 have h1:= (distance_lt_sq_iff y a (r/2) (by grind)).mpr hya
 have htri:=distance_triangle y a x
 exact ⟨y,hy,(distance_lt_sq_iff y x r hr).mp (by grind)⟩
theorem separated_continuous_levels {n:Nat}(U:Vec (K:=K) n→Prop)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (lambda:Vec (K:=K) n→K)(hCont:RelativeContinuous (Closure U) lambda)(s1 s2:K)(hs:s1<s2):
 ∃δ:K,0<δ∧∀x y,Closure U x→Closure U y→lambda x≤s1→s2≤lambda y→δ≤distance x y:=by
 classical
 by_cases h:∃δ:K,0<δ∧∀x y,Closure U x→Closure U y→lambda x≤s1→s2≤lambda y→δ≤distance x y
 · exact h
 · exfalso
   have hPairs:∀k:Nat,∃x y:Vec (K:=K) n,Closure U x∧Closure U y∧lambda x≤s1∧s2≤lambda y∧distance x y<rad (K:=K) k:=by
     intro k
     by_cases he:∃x y:Vec (K:=K) n,Closure U x∧Closure U y∧lambda x≤s1∧s2≤lambda y∧distance x y<rad (K:=K) k
     · exact he
     · exfalso;apply h
       refine ⟨rad k,rad_pos k,?_⟩
       intro x y hx hy hl hh
       by_cases h':rad (K:=K) k≤distance x y
       · exact h'
       · exact False.elim (he ⟨x,y,hx,hy,hl,hh,by grind⟩)
   let x:=fun k=>Classical.choose (hPairs k)
   let y:=fun k=>Classical.choose (Classical.choose_spec (hPairs k))
   have hSpec:∀k,Closure U (x k)∧Closure U (y k)∧lambda (x k)≤s1∧s2≤lambda (y k)∧distance (x k) (y k)<rad (K:=K) k:=
     fun k=>Classical.choose_spec (Classical.choose_spec (hPairs k))
   obtain ⟨a,ha,hcluster⟩:=cluster_exists x A B hAB (fun k=>hX _ (hSpec k).1)
   have hac:Closure U a:=by
     intro r hr
     obtain ⟨d,hd,hV⟩:=vnear_distSq_small a a (r/2) (by grind)
     -- Need uniform bound for arbitrary nearby point; use a fixed explicit coordinate radius.
     let S:=sumV (fun _:Fin n=>(1:K))
     have hS:0≤S:=sumV_nonneg _ (fun _=>by grind)
     let q:=r/(4*(S+1))
     have hq:0<q:=positive_div _ _ hr (by grind)
     obtain ⟨k,_,hk⟩:=hcluster q hq 0
     have hsQ:distSq a (x k)≤q*q*S:=by
       unfold distSq S;rw[←sumV_mul_left];apply sumV_mono
       intro i;have hh:=hk i;unfold Near at hh
       have hp:=OrderedRing.mul_pos (by grind:0<q-(x k i-a i)) (by grind:0<q+(x k i-a i));grind
     have heq:q*(4*(S+1))=r:=by unfold q;grind
     have hqS:0≤q*S:=OrderedRing.mul_nonneg (by grind) hS
     have hqsmall:q<r/2:=by grind
     have hqSsmall:q*S<r/2:=by grind
     have h1:=OrderedRing.mul_lt_mul_of_pos_left hqSsmall hq
     have h2:=OrderedRing.mul_lt_mul_of_pos_right hqsmall (by grind:0<r/2)
     have hsQ':distSq (x k) a<(r/2)*(r/2):=by rw[distSymm];grind
     exact closure_contains_limit U a (x k) (hSpec k).1 r hr ((distance_lt_sq_iff _ _ _ (by grind)).mpr hsQ')
   let e:=(s2-s1)/3
   have he:0<e:=positive_div _ _ (by grind) (by grind)
   obtain ⟨r,hr,hR⟩:=hCont a hac e he
   let S:=sumV (fun _:Fin n=>(1:K))
   have hS:0≤S:=sumV_nonneg _ (fun _=>by grind)
   let q:=r/(8*(S+1))
   have hq:0<q:=positive_div _ _ hr (by grind)
   obtain ⟨N,hN⟩:=rad_tiny (r/2) (by grind)
   obtain ⟨k,hkN,hk⟩:=hcluster q hq N
   have hsQ:distSq a (x k)≤q*q*S:=by
     unfold distSq S;rw[←sumV_mul_left];apply sumV_mono
     intro i;have hh:=hk i;unfold Near at hh
     have hp:=OrderedRing.mul_pos (by grind:0<q-(x k i-a i)) (by grind:0<q+(x k i-a i));grind
   have heq:q*(8*(S+1))=r:=by unfold q;grind
   have hqS:0≤q*S:=OrderedRing.mul_nonneg (by grind) hS
   have hqsmall:q<r/2:=by grind
   have hqSsmall:q*S<r/2:=by grind
   have h1:=OrderedRing.mul_lt_mul_of_pos_left hqSsmall hq
   have h2:=OrderedRing.mul_lt_mul_of_pos_right hqsmall (by grind:0<r/2)
   have hxa:distance (x k) a<r/2:=(distance_lt_sq_iff _ _ _ (by grind)).mpr (by rw[distSymm];grind)
   have hxy:distance (y k) (x k)<r/2:=by rw[distance_symm];have:=(hSpec k).2.2.2.2;have:=rad_mono (K:=K) hkN;grind
   have htri:=distance_triangle (y k) (x k) a
   have hya:distance (y k) a<r:=by grind
   have hxR:=hR (x k) (hSpec k).1 ((distance_lt_sq_iff _ _ r hr).mp (by grind))
   have hyR:=hR (y k) (hSpec k).2.1 ((distance_lt_sq_iff _ _ r hr).mp hya)
   have hxlow:lambda (x k)≤s1:=(hSpec k).2.2.1
   have hyhigh:s2≤lambda (y k):=(hSpec k).2.2.2.1
   unfold Near at hxR hyR;unfold e at hxR hyR;grind
#print axioms SmartNetworkContinuousGlue.separated_continuous_levels
theorem distance_set_inf {n:Nat}(P:Vec (K:=K) n→Prop)(hne:∃x,P x)(x:Vec (K:=K) n):
 ∃d:K,0≤d∧(∀y,P y→d≤distance x y)∧(∀b:K,(∀y,P y→b≤distance x y)→b≤d):=by
 let Q:=fun v:K=>∃y,P y∧v= -distance x y
 obtain ⟨y,hy⟩:=hne
 have hQ:Q (-distance x y):=⟨y,hy,rfl⟩
 have hupper:∀v,Q v→v≤0:=by rintro v ⟨y,hy,rfl⟩;have:=(distance_spec x y).1;grind
 obtain ⟨M,hM,hmin⟩:=CompleteOrder.supremum Q ⟨_,hQ⟩ ⟨0,hupper⟩
 refine ⟨-M,?_,?_,?_⟩
 · have h:=hmin 0 hupper;grind
 · intro y hy;have h:=hM (-distance x y) ⟨y,hy,rfl⟩;grind
 · intro b hb
   have h:=hmin (-b) (by rintro v ⟨y,hy,rfl⟩;have:=hb y hy;grind)
   grind
noncomputable def distTo {n:Nat}(P:Vec (K:=K) n→Prop)(hne:∃x,P x)(x:Vec (K:=K) n):K:=
 Classical.choose (distance_set_inf P hne x)
theorem distTo_spec {n:Nat}(P:Vec (K:=K) n→Prop)(hne:∃x,P x)(x:Vec (K:=K) n):
 0≤distTo P hne x∧(∀y,P y→distTo P hne x≤distance x y)∧(∀b:K,(∀y,P y→b≤distance x y)→b≤distTo P hne x):=
 Classical.choose_spec (distance_set_inf P hne x)
theorem distTo_lip {n:Nat}(P:Vec (K:=K) n→Prop)(hne:∃x,P x)(x y:Vec (K:=K) n):
 -(distance x y)≤distTo P hne x-distTo P hne y∧distTo P hne x-distTo P hne y≤distance x y:=by
 have hx:=distTo_spec P hne x
 have hy:=distTo_spec P hne y
 have hxy:distTo P hne x-distance x y≤distTo P hne y:=hy.2.2 _ (fun z hz=>by have h1:=hx.2.1 z hz;have h2:=distance_triangle x y z;grind)
 have hyx:distTo P hne y-distance y x≤distTo P hne x:=hx.2.2 _ (fun z hz=>by have h1:=hy.2.1 z hz;have h2:=distance_triangle y x z;grind)
 rw[distance_symm y x] at hyx;grind
theorem distTo_zero {n:Nat}(P:Vec (K:=K) n→Prop)(hne:∃x,P x)(x:Vec (K:=K) n)(hx:P x):
 distTo P hne x=0:=by
 have h:=distTo_spec P hne x
 have h1:=h.2.1 x hx
 rw[distance_self] at h1;grind
theorem continuous_levels_cutoff {n:Nat}(U:Vec (K:=K) n→Prop)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (lambda:Vec (K:=K) n→K)(hCont:RelativeContinuous (Closure U) lambda)(s1 s2:K)(hs:s1<s2):
 ∃chi:Vec (K:=K) n→K,∃C:K,0≤C∧(∀x,0≤chi x∧chi x≤1)∧
 (∀x,Closure U x→lambda x≤s1→chi x=0)∧(∀x,Closure U x→s2≤lambda x→chi x=1)∧
 (∀x y,(chi x-chi y)*(chi x-chi y)≤C*C*distSq x y):=by
 classical
 let P:=fun x=>Closure U x∧lambda x≤s1
 by_cases hne:∃x,P x
 · obtain ⟨δ,hδ,hsep⟩:=separated_continuous_levels U A B hAB hX lambda hCont s1 s2 hs
   let chi:=fun x=>clip 0 1 (distTo P hne x/δ)
   let C:=1/δ
   have hC:0<C:=positive_div _ _ (by grind) hδ
   refine ⟨chi,C,by grind,fun x=>clip_bound 0 1 _ (by grind),?_,?_,?_⟩
   · intro x hx hl
     unfold chi;rw[distTo_zero P hne x ⟨hx,hl⟩]
     have he:0/δ=0:=by grind
     rw[he];exact clip_fixed _ _ _ (by grind) (by grind)
   · intro y hy hh
     have hdist:δ≤distTo P hne y:=(distTo_spec P hne y).2.2 _ (fun x hx=>by rw[distance_symm];exact hsep x y hx.1 hy hx.2 hh)
     have h1:1≤distTo P hne y/δ:=by
       by_cases h:1≤distTo P hne y/δ
       · exact h
       · have hm:=OrderedRing.mul_lt_mul_of_pos_right (by grind:distTo P hne y/δ<1) hδ
         have he:distTo P hne y/δ*δ=distTo P hne y:=by grind
         rw[he] at hm;grind
     unfold chi clip
     split
     · grind
     · split
       · rfl
       · grind
   · intro x y
     have hclip:=clip_nonexpansive 0 1 (distTo P hne x/δ) (distTo P hne y/δ) (by grind)
     have hlip:=distTo_lip P hne x y
     have hsq:(distTo P hne x-distTo P hne y)*(distTo P hne x-distTo P hne y)≤distSq x y:=by
       have hp:=OrderedRing.mul_nonneg (by grind:0≤distance x y-(distTo P hne x-distTo P hne y)) (by grind:0≤distance x y+(distTo P hne x-distTo P hne y))
       have he:distance x y*distance x y=distSq x y:=(distance_spec x y).2
       grind
     have hm:=OrderedRing.mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
     have he:distTo P hne x/δ-distTo P hne y/δ=C*(distTo P hne x-distTo P hne y):=by unfold C;grind
     rw[he] at hclip
     unfold chi
     grind
 · refine ⟨fun _=>1,0,by grind,fun _=>by grind,?_,fun _ _ _=>rfl,?_⟩
   · intro x hx hl;exact False.elim (hne ⟨x,hx,hl⟩)
   · intro x y;grind
#print axioms SmartNetworkContinuousGlue.continuous_levels_cutoff
def zeroVec {d:Nat}:Vec (K:=K) d:=fun _=>0
noncomputable def normD {d:Nat}(v:Vec (K:=K) d):K:=distance v zeroVec
theorem normD_spec {d:Nat}(v:Vec (K:=K) d):0≤normD v∧normD v*normD v=norm2 v:=by
 have h:=distance_spec v (zeroVec (K:=K) (d:=d))
 have he:distSq v zeroVec=norm2 v:=by unfold distSq norm2 dot zeroVec;congr 1;funext i;grind
 rw[he] at h;exact h
theorem normD_sub {d:Nat}(v w:Vec (K:=K) d):normD (subV v w)=distance v w:=by
 apply positive_square_unique _ _ (normD_spec _).1 (distance_spec _ _).1
 rw[(normD_spec _).2,(distance_spec _ _).2,dist_norm]
theorem normD_add {d:Nat}(v w:Vec (K:=K) d):normD (addV v w)≤normD v+normD w:=by
 have h:=distance_triangle (addV v w) w (zeroVec (K:=K) (d:=d))
 have he:subV (addV v w) w=v:=by funext i;unfold addV subV;grind
 rw[←normD_sub (addV v w) w,he] at h
 exact h
theorem normD_scale_bound {d:Nat}(v:Vec (K:=K) d)(c a:K)(ha:0≤a)(hca:c*c≤a*a):
 normD (scaleV c v)≤a*normD v:=by
 have hn:=normD_spec v
 have hscale:=normD_spec (scaleV c v)
 rw[norm_scale,←hn.2] at hscale
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hca (sq_nonneg (normD v))
 exact sq_le_sign _ _ (OrderedRing.mul_nonneg ha hn.1) (by grind)
noncomputable def cutoffMap {n d:Nat}(u v:Vec (K:=K) n→Vec (K:=K) d)(chi:Vec (K:=K) n→K)(eps:K):
 Vec (K:=K) n→Vec (K:=K) d:=fun x i=>u x i+eps*chi x*(v x i-u x i)
theorem cutoff_pair_bound {n d:Nat}(u v:Vec (K:=K) n→Vec (K:=K) d)(chi:Vec (K:=K) n→K)
 (eps K0 M C:K)(heps:0≤eps)(heps1:eps≤1)(hK:0≤K0)(_hM:0≤M)(hC:0≤C)
 (y z:Vec (K:=K) n)(hchi:0≤chi y∧chi y≤1)
 (hchiL:(chi y-chi z)*(chi y-chi z)≤K0*K0*distSq y z)
 (hu:distSq (u y) (u z)≤C*C*distSq y z)(hv:distSq (v y) (v z)≤C*C*distSq y z)
 (hDiff:distance (v z) (u z)≤M):
 distSq (cutoffMap u v chi eps y) (cutoffMap u v chi eps z)≤
 (C+eps*K0*M)*(C+eps*K0*M)*distSq y z:=by
 let D:=distance y z
 have hD:0≤D:=(distance_spec y z).1
 let t:=eps*chi y
 have ht:0≤t:=OrderedRing.mul_nonneg heps hchi.1
 have ht1:t≤1:=by
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hchi.2 heps;unfold t;grind
 let P:=scaleV (1-t) (subV (u y) (u z))
 let Q:=scaleV t (subV (v y) (v z))
 let R:=scaleV (eps*(chi y-chi z)) (subV (v z) (u z))
 have he:subV (cutoffMap u v chi eps y) (cutoffMap u v chi eps z)=addV (addV P Q) R:=by
   funext i;unfold cutoffMap subV addV P Q R scaleV t;unfold subV;grind
 have huD:distance (u y) (u z)≤C*D:=(distance_le_iff _ _ _ (OrderedRing.mul_nonneg hC hD)).mpr (by have he:= (distance_spec y z).2;change D*D=distSq y z at he;rw[←he] at hu;grind)
 have hvD:distance (v y) (v z)≤C*D:=(distance_le_iff _ _ _ (OrderedRing.mul_nonneg hC hD)).mpr (by have he:= (distance_spec y z).2;change D*D=distSq y z at he;rw[←he] at hv;grind)
 have hP: normD P≤(1-t)*(C*D):=by
   have h:=normD_scale_bound (subV (u y) (u z)) (1-t) (1-t) (by grind) (by grind)
   rw[normD_sub] at h
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left huD (by grind:0≤1-t)
   unfold P;grind
 have hQ: normD Q≤t*(C*D):=by
   have h:=normD_scale_bound (subV (v y) (v z)) t t ht (by grind)
   rw[normD_sub] at h
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hvD ht
   unfold Q;grind
 have hE:0≤eps*K0*D:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg heps hK) hD
 have hRsq:(eps*(chi y-chi z))*(eps*(chi y-chi z))≤(eps*K0*D)*(eps*K0*D):=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_left hchiL (sq_nonneg eps)
   rw[←(distance_spec y z).2] at h
   change eps*eps*((chi y-chi z)*(chi y-chi z))≤eps*eps*(K0*K0*(D*D)) at h
   grind
 have hR: normD R≤eps*K0*D*M:=by
   have h:=normD_scale_bound (subV (v z) (u z)) _ _ hE hRsq
   rw[normD_sub] at h
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hDiff hE
   unfold R;grind
 have hsum1:=normD_add P Q
 have hsum2:=normD_add (addV P Q) R
 rw[←he,normD_sub] at hsum2
 have hbound:distance (cutoffMap u v chi eps y) (cutoffMap u v chi eps z)≤(C+eps*K0*M)*D:=by grind
 have hsq:=square_mono _ _ (distance_spec _ _).1 hbound
 rw[(distance_spec _ _).2] at hsq
 rw[←(distance_spec y z).2]
 exact (by change distSq (cutoffMap u v chi eps y) (cutoffMap u v chi eps z)≤(C+eps*K0*M)*(C+eps*K0*M)*(D*D);grind)
omit [CompleteOrder K] in
theorem LocalLip_open_restrict {n d:Nat}(U V:Vec (K:=K) n→Prop)(hVU:∀x,V x→U x)(hV:OpenSet V)
 (f:Vec (K:=K) n→Vec (K:=K) d)(x:Vec (K:=K) n)(hx:V x)(c:K):
 LocalLip U f x c↔LocalLip V f x c:=by
 constructor
 · rintro ⟨r,hr,h⟩;exact ⟨r,hr,fun y z hy hz hdy hdz=>h y z (hVU y hy) (hVU z hz) hdy hdz⟩
 · rintro ⟨r,hr,h⟩
   obtain ⟨s,hs,hS⟩:=hV x hx
   obtain ⟨q,hq,hqr,hqs⟩:=minpos r s hr hs
   have h1:=square_mono q r (by grind) (by grind)
   have h2:=square_mono q s (by grind) (by grind)
   refine ⟨q,hq,?_⟩
   intro y z hy hz hdy hdz
   exact h y z (hS y (by grind)) (hS z (by grind)) (by grind) (by grind)
omit [CompleteOrder K] in
theorem ExactLip_open_restrict {n d:Nat}(U V:Vec (K:=K) n→Prop)(hVU:∀x,V x→U x)(hV:OpenSet V)
 (f:Vec (K:=K) n→Vec (K:=K) d)(x:Vec (K:=K) n)(hx:V x)(c:K)(h:ExactLip U f x c):ExactLip V f x c:=by
 have he:=LocalLip_open_restrict U V hVU hV f x hx
 exact ⟨h.1,fun k hk=>(he k).mp (h.2.1 k hk),fun k hk h'=>h.2.2 k hk ((he k).mpr h')⟩
theorem cutoff_map_global {n d:Nat}(X:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)(chi:Vec (K:=K) n→K)
 (eps K0 M C:K)(heps:0≤eps)(heps1:eps≤1)(hK:0≤K0)(hM:0≤M)(hC:0≤C)
 (hchi:∀x,0≤chi x∧chi x≤1)(hchiL:∀x y,(chi x-chi y)*(chi x-chi y)≤K0*K0*distSq x y)
 (hu:GlobalLip X u C)(hv:GlobalLip X v C)(hDiff:∀x,X x→distance (v x) (u x)≤M):
 GlobalLip X (cutoffMap u v chi eps) (C+eps*K0*M):=by
 intro y z hy hz
 exact cutoff_pair_bound u v chi eps K0 M C heps heps1 hK hM hC y z (hchi y) (hchiL y z) (hu y z hy hz) (hv y z hy hz) (hDiff z hz)
theorem cutoff_local_low {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (Lu Lv:Vec (K:=K) n→K)(hu:∀x,U x→ExactLip U u x (Lu x))(hv:∀x,U x→ExactLip U v x (Lv x))
 (chi:Vec (K:=K) n→K)(eps K0 M s2:K)(heps:0≤eps)(heps1:eps≤1)(hK:0≤K0)(hM:0≤M)(hs2:0≤s2)
 (hchi:∀x,0≤chi x∧chi x≤1)(hchiL:∀x y,(chi x-chi y)*(chi x-chi y)≤K0*K0*distSq x y)
 (hDiff:∀x,U x→distance (v x) (u x)≤M)(x:Vec (K:=K) n)(hx:U x)(huL:Lu x≤s2)(hvL:Lv x≤s2)
 (Lw:K)(hw:ExactLip U (cutoffMap u v chi eps) x Lw):Lw≤s2+eps*K0*M:=by
 have hE:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg heps hK) hM
 apply exact_upper U _ x Lw _ hw (by grind)
 intro c hc
 let C:=c-eps*K0*M
 have hC:0≤C:=by unfold C;grind
 obtain ⟨r,hr,hR⟩:=(hu x hx).2.1 C (by unfold C;grind)
 obtain ⟨s,hs,hS⟩:=(hv x hx).2.1 C (by unfold C;grind)
 obtain ⟨q,hq,hqr,hqs⟩:=minpos r s hr hs
 have h1:=square_mono q r (by grind) (by grind)
 have h2:=square_mono q s (by grind) (by grind)
 refine ⟨q,hq,?_⟩
 intro y z hy hz hdy hdz
 have h:=cutoff_pair_bound u v chi eps K0 M C heps heps1 hK hM hC y z (hchi y) (hchiL y z)
   (hR y z hy hz (by grind) (by grind)) (hS y z hy hz (by grind) (by grind)) (hDiff z hz)
 unfold C at h;grind
theorem cutoff_local_high {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (Lu Lv:Vec (K:=K) n→K)(hu:∀x,U x→ExactLip U u x (Lu x))(hv:∀x,U x→ExactLip U v x (Lv x))
 (chi:Vec (K:=K) n→K)(eps M:K)(heps:0≤eps)(heps1:eps≤1)(hM:0≤M)
 (hchi:∀x,0≤chi x∧chi x≤1)(hDiff:∀x,U x→distance (v x) (u x)≤M)
 (x:Vec (K:=K) n)(hx:U x)(hLv:Lv x≤Lu x)
 (hNear:∃r:K,0<r∧∀y,U y→distSq y x<r*r→chi y=1)
 (Lw:K)(hw:ExactLip U (cutoffMap u v chi eps) x Lw):Lw≤Lu x:=by
 apply exact_upper U _ x Lw _ hw (hu x hx).1
 intro c hc
 have hC:0≤c:=by have:=(hu x hx).1;grind
 obtain ⟨r,hr,hR⟩:=(hu x hx).2.1 c hc
 obtain ⟨s,hs,hS⟩:=(hv x hx).2.1 c (by grind)
 obtain ⟨k,hk,hkR⟩:=hNear
 obtain ⟨q,hq,hqr,hqs⟩:=minpos r s hr hs
 obtain ⟨p,hp,hpq,hpk⟩:=minpos q k hq hk
 have h1:=square_mono p r (by grind) (by grind)
 have h2:=square_mono p s (by grind) (by grind)
 have h3:=square_mono p k (by grind) (by grind)
 refine ⟨p,hp,?_⟩
 intro y z hy hz hdy hdz
 have hh1:=hkR y hy (by grind)
 have hh2:=hkR z hz (by grind)
 have h:=cutoff_pair_bound u v chi eps 0 M c heps heps1 (by grind) hM hC y z (hchi y)
   (by rw[hh1,hh2];grind)
   (hR y z hy hz (by grind) (by grind)) (hS y z hy hz (by grind) (by grind)) (hDiff z hz)
 grind
#print axioms SmartNetworkContinuousGlue.cutoff_local_low
#print axioms SmartNetworkContinuousGlue.cutoff_local_high
omit [CompleteOrder K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem closure_subset {n:Nat}(U V:Vec (K:=K) n→Prop)(hVU:∀x,V x→U x):∀x,Closure V x→Closure U x:=by
 intro x hx r hr
 obtain ⟨y,hy,hd⟩:=hx r hr
 exact ⟨y,hVU y hy,hd⟩
theorem common_boundary_bounds_difference {n d:Nat}(U:Vec (K:=K) n→Prop)
 (A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (b0:Vec (K:=K) n)(hb0:Boundary U b0)
 (u v:Vec (K:=K) n→Vec (K:=K) d)(C:K)(hC:0≤C)
 (hu:GlobalLip (Closure U) u C)(hv:GlobalLip (Closure U) v C)(hbd:u b0=v b0):
 ∃M:K,0≤M∧∀x,Closure U x→distance (v x) (u x)≤M:=by
 let D:=sumV (fun _:Fin n=>(B-A)*(B-A))
 have hD:0≤D:=sumV_nonneg _ (fun _=>sq_nonneg _)
 refine ⟨2*C*(D+1),?_,?_⟩
 · have h1:=OrderedRing.mul_nonneg hC (by grind:0≤D+1);grind
 · intro x hx
   have hd:=cube_distance_bound A B hAB x b0 (hX x hx) (hX b0 hb0.1)
   have hdist:distance x b0≤D+1:=(distance_le_iff _ _ _ (by grind)).mpr (by have:=sq_nonneg D;grind)
   have huv:=global_distance_bound _ v C hC hv x b0 hx hb0.1
   have huu:=global_distance_bound _ u C hC hu b0 x hb0.1 hx
   rw[distance_symm b0 x] at huu
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hdist hC
   have htri:=distance_triangle (v x) (v b0) (u x)
   rw[←hbd] at htri;grind
def PiecewiseTight {n d:Nat}(U Gamma:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K):Prop:=
 ∀x,U x→¬Gamma x→∃V:Vec (K:=K) n→Prop,OpenSet V∧V x∧(∀y,V y→U y)∧
 (∀y,Boundary V y→Boundary U y∨(U y∧Gamma y))∧TightMap (Closure V) V (Boundary V) u Lu
def InterfaceRigidity {n d:Nat}(U Gamma:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K):Prop:=
 ∀s:K,0<s→∀v Lv,Competitor (Closure U) U (Boundary U) u v Lv→(∀x,U x→Lv x≤Lu x∨Lv x≤s)→
 ∀x,U x→Gamma x→s<Lu x→u x=v x
theorem continuous_interface_glue {n d:Nat}(U Gamma:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
 (u:Vec (K:=K) (n+1)→Vec (K:=K) d)(Lu:Vec (K:=K) (n+1)→K)(C:K)(hC:0≤C)
 (huG:GlobalLip (Closure U) u C)(hu:∀x,U x→ExactLip U u x (Lu x))(hCont:RelativeContinuous (Closure U) Lu)
 (hPiece:PiecewiseTight U Gamma u Lu):
 TightMap (Closure U) U (Boundary U) u Lu↔InterfaceRigidity U Gamma u Lu:=by
 let D:=sumV (fun _:Fin (n+1)=>(B-A)*(B-A))
 have hD:0≤D:=sumV_nonneg _ (fun _=>sq_nonneg _)
 have hDist:∀x,Closure U x→distSq x p0≤D:=fun x hx=>cube_distance_bound A B hAB x p0 (hX x hx) (hX p0 (closure_inside U p0 hp0))
 have hRigid:=actual_rigidity_equiv (Closure U) U (Boundary U) (closure_inside U) hOpen u Lu C hC huG hu p0 (closure_inside U p0 hp0) D hD hDist
 constructor
 · intro hT s hs v Lv hv hmax x hx _ hsx
   exact hRigid.mp hT s hs v Lv hv hmax x hx hsx
 · intro hI
   apply hRigid.mpr
   intro s hs v Lv hv hmax x hx hsx
   by_cases hGamma:Gamma x
   · exact hI s hs v Lv hv hmax x hx hGamma hsx
   by_cases he:u x=v x
   · exact he
   exfalso
   obtain ⟨V,hV,hVx,hVU,hVB,hTV⟩:=hPiece x hx hGamma
   obtain ⟨⟨Cv,hCv,hvG⟩,hvbd,hvL⟩:=hv
   let J:=C+Cv
   have hJ:0≤J:=by unfold J;grind
   have huG':=global_lip_mono (Closure U) u C J hC (by unfold J;grind) huG
   have hvG':=global_lip_mono (Closure U) v Cv J hCv (by unfold J;grind) hvG
   let outside:Vec (K:=K) (n+1):=fun _=>B+1
   have hout:¬U outside:=by intro h;have hB:=(hX outside (closure_inside U outside h)) 0;unfold outside at hB;grind
   obtain ⟨b0,hb0,_⟩:=interior_anchor U hOpen outside p0 hout hp0
   obtain ⟨M,hM,hDiff⟩:=common_boundary_bounds_difference U A B hAB hX b0 hb0 u v J hJ huG' hvG' (hvbd b0 hb0)
   let s1:=(2*s+Lu x)/3
   let s2:=(s+2*Lu x)/3
   have hss1:s<s1:=by unfold s1;grind
   have hs12:s1<s2:=by unfold s1 s2;grind
   have hs2x:s2<Lu x:=by unfold s2;grind
   obtain ⟨chi,K0,hK,hchi,hzero,hone,hchiL⟩:=continuous_levels_cutoff U A B hAB hX Lu hCont s1 s2 hs12
   have hKM:0≤K0*M:=OrderedRing.mul_nonneg hK hM
   let E:=(Lu x-s2)/(K0*M+1)
   have hE:0<E:=positive_div _ _ (by grind) (by grind)
   obtain ⟨eps,heps,heps1,hepsE⟩:=minpos 1 E (by grind) hE
   let s3:=s2+eps*K0*M
   have heq:E*(K0*M+1)=Lu x-s2:=by unfold E;grind
   have hmul:=OrderedRing.mul_lt_mul_of_pos_right hepsE (by grind:0<K0*M+1)
   rw[heq] at hmul
   have hEps:0≤eps*K0*M:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hK) hM
   have hs3:0<s3:=by unfold s3;grind
   have hs3x:s3<Lu x:=by unfold s3;grind
   let w:=cutoffMap u v chi eps
   let Cw:=J+eps*K0*M
   have hCw:0≤Cw:=by unfold Cw;grind
   have hwG:GlobalLip (Closure U) w Cw:=cutoff_map_global _ u v chi eps K0 M J (by grind) (by grind) hK hM hJ hchi hchiL huG' hvG' hDiff
   let Lw:=fun y=>Classical.choose (exact_lip_exists U w Cw hCw (fun a b ha hb=>hwG a b (closure_inside U a ha) (closure_inside U b hb)) y)
   have hwL:∀y,ExactLip U w y (Lw y):=fun y=>Classical.choose_spec (exact_lip_exists U w Cw hCw (fun a b ha hb=>hwG a b (closure_inside U a ha) (closure_inside U b hb)) y)
   have hWmax:∀y,U y→Lw y≤Lu y∨Lw y≤s3:=by
     intro y hy
     by_cases h:Lu y≤s2
     · right
       have hLv:Lv y≤s2:=by obtain hh|hh:=hmax y hy <;> grind
       exact cutoff_local_low U u v Lu Lv hu hvL chi eps K0 M s2 (by grind) (by grind) hK hM (by grind) hchi hchiL (fun z hz=>hDiff z (closure_inside U z hz)) y hy h hLv (Lw y) (hwL y)
     · left
       have hLv:Lv y≤Lu y:=by obtain hh|hh:=hmax y hy <;> grind
       have hNear:∃r:K,0<r∧∀z,U z→distSq z y<r*r→chi z=1:=by
         let e:=(Lu y-s2)/2
         have he:0<e:=positive_div _ _ (by grind) (by grind)
         obtain ⟨r,hr,hR⟩:=hCont y (closure_inside U y hy) e he
         refine ⟨r,hr,?_⟩
         intro z hz hd
         have hh:=hR z (closure_inside U z hz) hd
         unfold Near e at hh
         exact hone z (closure_inside U z hz) (by grind)
       exact cutoff_local_high U u v Lu Lv hu hvL chi eps M (by grind) (by grind) hM hchi (fun z hz=>hDiff z (closure_inside U z hz)) y hy hLv hNear (Lw y) (hwL y)
   have hwb:∀y,Boundary V y→u y=w y:=by
     intro y hy
     obtain hb|⟨hyU,hyG⟩:=hVB y hy
     · funext i;unfold w cutoffMap;rw[←hvbd y hb];grind
     · by_cases h:s<Lu y
       · have hh:=hI s hs v Lv ⟨⟨Cv,hCv,hvG⟩,hvbd,hvL⟩ hmax y hyU hyG h
         funext i;unfold w cutoffMap;rw[←hh];grind
       · have h0:=hzero y (closure_inside U y hyU) (by grind)
         funext i;unfold w cutoffMap;rw[h0];grind
   have hχx:=hone x (closure_inside U x hx) (by grind)
   have hne:u x≠w x:=by
     intro h
     apply he
     funext i
     have hh:=congrArg (fun v:Vec (K:=K) d=>v i) h
     change u x i=u x i+eps*chi x*(v x i-u x i) at hh
     rw[hχx] at hh;grind
   have hVC:∀y,Closure V y→Closure U y:=closure_subset U V hVU
   have huV:GlobalLip (Closure V) u C:=fun a b ha hb=>huG a b (hVC a ha) (hVC b hb)
   have huLV:∀y,V y→ExactLip V u y (Lu y):=fun y hy=>ExactLip_open_restrict U V hVU hV u y hy _ (hu y (hVU y hy))
   have hwGV:GlobalLip (Closure V) w Cw:=fun a b ha hb=>hwG a b (hVC a ha) (hVC b hb)
   have hwLV:∀y,V y→ExactLip V w y (Lw y):=fun y hy=>ExactLip_open_restrict U V hVU hV w y hy _ (hwL y)
   have hDV:∀y,Closure V y→distSq y x≤D:=fun y hy=>cube_distance_bound A B hAB y x (hX y (hVC y hy)) (hX x (closure_inside U x hx))
   have hRV:RigidityMap (Closure V) V (Boundary V) u Lu:=(actual_rigidity_equiv (Closure V) V (Boundary V) (closure_inside V) hV u Lu C hC huV huLV x (closure_inside V x hVx) D hD hDV).mp hTV
   exact hne (hRV s3 hs3 w Lw ⟨⟨Cw,hCw,hwGV⟩,hwb,hwLV⟩ (fun y hy=>hWmax y (hVU y hy)) x hVx hs3x)
#print axioms SmartNetworkContinuousGlue.continuous_interface_glue
end Field
end SmartNetworkContinuousGlue
