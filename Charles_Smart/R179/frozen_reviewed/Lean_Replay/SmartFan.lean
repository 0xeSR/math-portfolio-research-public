import SmartPathRestriction
namespace SmartFan
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential SmartNetworkContinuousGlue SmartNetworkIntegralSymm SmartPathCriterion SmartPathRestriction
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
def scalarMap {n:Nat}(f:Vec (K:=K) n→K):Vec (K:=K) n→Vec (K:=K) 1:=fun x _=>f x
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar_distSq {n:Nat}(f:Vec (K:=K) n→K)(x y:Vec (K:=K) n):
 distSq (scalarMap f x) (scalarMap f y)=(f x-f y)*(f x-f y):=by
 unfold distSq scalarMap;rw[sumV];simp[sumV];grind
def fanMap {n d:Nat}(f:Vec (K:=K) n→K)(b c:Vec (K:=K) n→Vec (K:=K) d):Vec (K:=K) n→Vec (K:=K) d:=
 fun x i=>f x*b x i+c x i
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem fan_endpoint_distance_eq {n d:Nat}(f:Vec (K:=K) n→K)(b c:Vec (K:=K) n→Vec (K:=K) d)
 (x y:Vec (K:=K) n)(hb:b x=b y)(hc:c x=c y)(hn:norm2 (b x)=1):
 distSq (fanMap f b c x) (fanMap f b c y)=distSq (scalarMap f x) (scalarMap f y):=by
 rw[dist_norm,scalar_distSq]
 have he:subV (fanMap f b c x) (fanMap f b c y)=scaleV (f x-f y) (b x):=by
   funext i
   unfold subV fanMap scaleV
   rw[←hb,←hc];grind
 rw[he,norm_scale,hn];grind
theorem fan_endpoint_distance {n d:Nat}(f:Vec (K:=K) n→K)(b c:Vec (K:=K) n→Vec (K:=K) d)
 (x y:Vec (K:=K) n)(hb:b x=b y)(hc:c x=c y)(hn:norm2 (b x)=1):
 distance (fanMap f b c x) (fanMap f b c y)=distance (scalarMap f x) (scalarMap f y):=by
 apply positive_square_unique _ _ (distance_spec _ _).1 (distance_spec _ _).1
 rw[(distance_spec _ _).2,(distance_spec _ _).2,fan_endpoint_distance_eq f b c x y hb hc hn]
def ScalarFanPath {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)(Lf:Vec (K:=K) n→K)
 (b c:Vec (K:=K) n→Vec (K:=K) d)(x:Vec (K:=K) n):Prop:=
 ∃(gamma:K→Vec (K:=K) n)(D t0:K),0<D∧CurveLegal U gamma∧CurveLip gamma D∧
 Boundary U (gamma 0)∧Boundary U (gamma 1)∧0<t0∧t0<1∧gamma t0=x∧
 (∀t:K,0<t→t<1→Lf x≤Lf (gamma t))∧
 upperIntegral (fun t=>Lf (gamma t))*D≤distance (scalarMap f (gamma 0)) (scalarMap f (gamma 1))∧
 b (gamma 0)=b (gamma 1)∧c (gamma 0)=c (gamma 1)∧norm2 (b (gamma 0))=1
theorem calibrated_fan_tight {n d:Nat}(U:Vec (K:=K) n→Prop)
 (f:Vec (K:=K) n→K)(Lf:Vec (K:=K) n→K)(b c:Vec (K:=K) n→Vec (K:=K) d)
 (L:K)(hL:0≤L)(hG:GlobalLip (Closure U) (fanMap f b c) L)
 (hu:∀x,U x→ExactLip U (fanMap f b c) x (Lf x))(hPath:∀x,U x→0<Lf x→ScalarFanPath U f Lf b c x):
 TightMap (Closure U) U (Boundary U) (fanMap f b c) Lf:=by
 apply arbitrary_path_tight_criterion U (fanMap f b c) Lf L hL hG hu
 intro x hx hLx
 obtain ⟨gamma,D,t0,hD,hlegal,hgamma,hB0,hB1,ht0,ht1,htx,hmon,hSat,hb,hc,hn⟩:=hPath x hx hLx
 refine ⟨gamma,D,t0,hD,hlegal,hgamma,hB0,hB1,ht0,ht1,htx,hmon,?_⟩
 rw[fan_endpoint_distance f b c _ _ hb hc hn];exact hSat
def takeV {n k:Nat}(u:Vec (K:=K) (n+k)):Vec (K:=K) n:=fun i=>u (Fin.castAdd k i)
def dropV {n k:Nat}(u:Vec (K:=K) (n+k)):Vec (K:=K) k:=fun i=>u (Fin.natAdd n i)
def joinV {n k:Nat}(x:Vec (K:=K) n)(y:Vec (K:=K) k):Vec (K:=K) (n+k):=Fin.addCases x y
omit [CompleteOrder K] [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem take_join {n k:Nat}(x:Vec (K:=K) n)(y:Vec (K:=K) k):takeV (joinV x y)=x:=by
 funext i;unfold takeV joinV;exact Fin.addCases_left i
omit [CompleteOrder K] [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem drop_join {n k:Nat}(x:Vec (K:=K) n)(y:Vec (K:=K) k):dropV (joinV x y)=y:=by
 funext i;unfold dropV joinV;exact Fin.addCases_right i
omit [CompleteOrder K] [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem join_take_drop {n k:Nat}(u:Vec (K:=K) (n+k)):joinV (takeV (n:=n) (k:=k) u) (dropV u)=u:=by
 funext i
 induction i using Fin.addCases with
 | left j=>exact Fin.addCases_left j
 | right j=>exact Fin.addCases_right j
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_split {n k:Nat}(f:Fin (n+k)→K):
 sumV f=sumV (takeV (n:=n) (k:=k) f)+sumV (dropV (n:=n) (k:=k) f):=by
 rw[←lsum_ofFn f,List.ofFn_add,lsum_append,lsum_ofFn,lsum_ofFn]
 rfl
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem distSq_split {n k:Nat}(u v:Vec (K:=K) (n+k)):
 distSq u v=distSq (takeV (n:=n) (k:=k) u) (takeV v)+distSq (dropV (n:=n) (k:=k) u) (dropV v):=by
 unfold distSq
 rw[sumV_split (n:=n) (k:=k)]
 rfl
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem distSq_join {n k:Nat}(x x':Vec (K:=K) n)(w w':Vec (K:=K) k):
 distSq (joinV x w) (joinV x' w')=distSq x x'+distSq w w':=by
 rw[distSq_split (n:=n) (k:=k),take_join,take_join,drop_join,drop_join]
theorem distance_join_fixed {n k:Nat}(x x':Vec (K:=K) n)(w:Vec (K:=K) k):
 distance (joinV x w) (joinV x' w)=distance x x':=by
 apply positive_square_unique _ _ (distance_spec _ _).1 (distance_spec _ _).1
 rw[(distance_spec _ _).2,(distance_spec _ _).2,distSq_join,distSq_same];grind
theorem distance_join_fixed_left {n k:Nat}(x:Vec (K:=K) n)(w w':Vec (K:=K) k):
 distance (joinV x w) (joinV x w')=distance w w':=by
 apply positive_square_unique _ _ (distance_spec _ _).1 (distance_spec _ _).1
 rw[(distance_spec _ _).2,(distance_spec _ _).2,distSq_join,distSq_same];grind
#print axioms SmartFan.calibrated_fan_tight
omit [CompleteOrder K] in
theorem projection_closure {n k:Nat}(U:Vec (K:=K) n→Prop)(V:Vec (K:=K) (n+k)→Prop)
 (hProj:∀z,V z→U (takeV (n:=n) (k:=k) z))(x:Vec (K:=K) (n+k))(hx:Closure V x):
 Closure U (takeV (n:=n) (k:=k) x):=by
 intro r hr
 obtain ⟨y,hy,hdy⟩:=hx r hr
 refine ⟨takeV y,hProj y hy,?_⟩
 have hh:=distSq_split (n:=n) (k:=k) y x
 have hn:=distSq_nonneg (dropV (n:=n) (k:=k) y) (dropV x)
 grind
def productMap {n k:Nat}(f:Vec (K:=K) n→K)(z:Vec (K:=K) (n+k)):Vec (K:=K) (1+k):=
 joinV (scalarMap f (takeV (n:=n) (k:=k) z)) (dropV z)
noncomputable def productProfile {n k:Nat}(Lf:Vec (K:=K) n→K)(z:Vec (K:=K) (n+k)):K:=raised Lf 1 (takeV (n:=n) (k:=k) z)
omit [CompleteOrder K] [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem product_join {n k:Nat}(f:Vec (K:=K) n→K)(x:Vec (K:=K) n)(w:Vec (K:=K) k):
 productMap f (joinV x w)=joinV (scalarMap f x) w:=by unfold productMap;rw[take_join,drop_join]
omit [CompleteOrder K] in
theorem product_global {n k:Nat}(U:Vec (K:=K) n→Prop)(V:Vec (K:=K) (n+k)→Prop)
 (hProj:∀z,V z→U (takeV (n:=n) (k:=k) z))(f:Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hf:GlobalLip (Closure U) (scalarMap f) L):
 GlobalLip (Closure V) (productMap (n:=n) (k:=k) f) (L+1):=by
 intro a b ha hb
 have h:=hf _ _ (projection_closure U V hProj a ha) (projection_closure U V hProj b hb)
 have h1:=distSq_split (n:=n) (k:=k) a b
 have h2:=distSq_split (n:=1) (k:=k) (productMap f a) (productMap f b)
 unfold productMap at h2
 rw[take_join,take_join,drop_join,drop_join] at h2
 unfold productMap
 rw[h1,h2]
 have hA:=distSq_nonneg (takeV (n:=n) (k:=k) a) (takeV b)
 have hB:=distSq_nonneg (dropV (n:=n) (k:=k) a) (dropV b)
 have hCL:=square_mono L (L+1) hL (by grind)
 have hC1:=square_mono (1:K) (L+1) (by grind) (by grind)
 have hma:=OrderedRing.mul_le_mul_of_nonneg_right hCL hA
 have hmb:=OrderedRing.mul_le_mul_of_nonneg_right hC1 hB
 grind
omit [CompleteOrder K] in
theorem product_local_exact {n k:Nat}(U:Vec (K:=K) n→Prop)(V:Vec (K:=K) (n+(k+1))→Prop)(hV:OpenSet V)
 (hProj:∀z,V z→U (takeV (n:=n) (k:=k+1) z))(f:Vec (K:=K) n→K)(Lf:Vec (K:=K) n→K)
 (hf:∀x,U x→ExactLip U (scalarMap f) x (Lf x)):
 ∀z,V z→ExactLip V (productMap (n:=n) (k:=k+1) f) z (productProfile Lf z):=by
 classical
 intro z hz
 let x:=takeV (n:=n) (k:=k+1) z
 let w:=dropV (n:=n) (k:=k+1) z
 have hzj:joinV x w=z:=join_take_drop z
 have hx:U x:=hProj z hz
 have hloc:=hf x hx
 have hP:Lf x≤productProfile Lf z∧(1:K)≤productProfile Lf z:=raised_bounds Lf 1 x
 refine ⟨by have:=hP.2;grind,?_,?_⟩
 · intro c hc
   obtain ⟨r,hr,hR⟩:=hloc.2.1 c (by have:=hP.1;grind)
   refine ⟨r,hr,?_⟩
   intro y y' hy hy' hdy hdy'
   have h1:=distSq_split (n:=n) (k:=k+1) y z
   have h2:=distSq_split (n:=n) (k:=k+1) y' z
   have hnon1:=distSq_nonneg (dropV (n:=n) (k:=k+1) y) (dropV z)
   have hnon2:=distSq_nonneg (dropV (n:=n) (k:=k+1) y') (dropV z)
   have hdyx:distSq (takeV (n:=n) (k:=k+1) y) x<r*r:=by change distSq (takeV (n:=n) (k:=k+1) y) (takeV z)<r*r;grind
   have hdyx':distSq (takeV (n:=n) (k:=k+1) y') x<r*r:=by change distSq (takeV (n:=n) (k:=k+1) y') (takeV z)<r*r;grind
   have h:=hR _ _ (hProj y hy) (hProj y' hy') hdyx hdyx'
   have he:=distSq_split (n:=n) (k:=k+1) y y'
   have he':=distSq_split (n:=1) (k:=k+1) (productMap (n:=n) f y) (productMap (n:=n) f y')
   unfold productMap at he'
   rw[take_join,take_join,drop_join,drop_join] at he'
   unfold productMap
   rw[he,he']
   have hn:=distSq_nonneg (dropV (n:=n) (k:=k+1) y) (dropV y')
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right (square_mono 1 c (by grind) (by have:=hP.2;grind)) hn
   grind
 · intro c hc hLocal
   obtain ⟨r,hr,hR⟩:=hLocal
   obtain ⟨s,hs,hS⟩:=hV z hz
   obtain ⟨q,hq,hqr,hqs⟩:=minpos r s hr hs
   have h1:=square_mono q r (by grind) (by grind)
   have h2:=square_mono q s (by grind) (by grind)
   have hLf:Lf x≤c:=by
     apply hloc.2.2 c hc
     refine ⟨q,hq,?_⟩
     intro y y' hy hy' hd hd'
     let a:=joinV y w
     let b:=joinV y' w
     have ha:distSq a z=distSq y x:=by rw[←hzj];unfold a;rw[distSq_join,distSq_same];grind
     have hb:distSq b z=distSq y' x:=by rw[←hzj];unfold b;rw[distSq_join,distSq_same];grind
     have haV:V a:=hS a (by grind)
     have hbV:V b:=hS b (by grind)
     have hh:=hR a b haV hbV (by grind) (by grind)
     unfold a b at hh
     rw[product_join,product_join,distSq_join,distSq_join,distSq_same] at hh
     grind
   have hOne:1≤c:=by
     let δ:=q/2
     have hd:0<δ:=positive_div _ _ hq (by grind)
     let a:=joinV x (shift w 0 δ)
     have ha:distSq a z=δ*δ:=by
       rw[←hzj];unfold a
       rw[distSq_join,distSq_same,shift_dist];grind
     have hδq:=square_mono δ q (by grind) (by unfold δ;grind)
     have hδr:δ*δ<r*r:=by
       have hp:=OrderedRing.mul_pos (by unfold δ;grind:0<r-δ) (by grind:0<r+δ)
       grind
     have hδs:δ*δ<s*s:=by
       have hp:=OrderedRing.mul_pos (by unfold δ;grind:0<s-δ) (by grind:0<s+δ)
       grind
     have haV:V a:=hS a (by grind)
     have h:=hR a z haV hz (by grind) (by rw[distSq_same];exact OrderedRing.mul_pos hr hr)
     rw[ha,←hzj] at h
     unfold a at h
     rw[product_join,product_join,distSq_join,distSq_same,shift_dist] at h
     by_cases hh:1≤c
     · exact hh
     · have hp:=OrderedRing.mul_pos (by grind:0<1-c) (by grind:0<1+c)
       have hm:=OrderedRing.mul_pos (by grind:0<1-c*c) (OrderedRing.mul_pos hd hd)
       grind
   exact raised_exact Lf 1 c x hLf hOne
#print axioms SmartFan.product_local_exact
omit [CompleteOrder K] in
theorem upper_cost_const_lower (c a b C:K)(h:UpperCost (fun _=>c) a b C):c*(b-a)≤C:=by
 induction h with
 | nil=>grind
 | cons a t b d C hat htb hd hupper hrest ih=>
   by_cases h:a=t
   · grind
   · have hc:=hupper ((a+t)/2) (by grind) (by grind)
     have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hc (by grind:0≤t-a)
     grind
theorem upper_integral_constant (c:K)(hc:0≤c):upperIntegral (fun _=>c)=c:=by
 have hC:=constant_upper_cost (fun _=>c) c hc (by grind)
 have hs:=upper_integral_spec (fun _=>c) ⟨c,hC⟩
 have h1:=hs.2.1 c hC
 have h2:=hs.2.2 c (fun C h=>by have hh:=upper_cost_const_lower c 0 1 C h;grind)
 grind
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shift_twice {d:Nat}(w:Vec (K:=K) d)(i:Fin d)(a b:K):shift (shift w i b) i (a-b)=shift w i a:=by
 funext j;unfold shift;split <;> simp_all only <;> grind
theorem shift_distance_linear {d:Nat}(w:Vec (K:=K) d)(i:Fin d)(a b:K)(hab:a≤b):
 distance (shift w i a) (shift w i b)=b-a:=by
 apply positive_square_unique _ _ (distance_spec _ _).1 (by grind)
 rw[(distance_spec _ _).2,distSymm,←shift_twice w i b a,shift_dist]
theorem lifted_curve_lip {n k:Nat}(gamma:K→Vec (K:=K) n)(D:K)(hgamma:CurveLip gamma D)(w:Vec (K:=K) k):
 CurveLip (fun t=>joinV (gamma t) w) D:=by
 intro s t hs hst ht;rw[distance_join_fixed];exact hgamma s t hs hst ht
theorem affine_restrict_exit_data {n:Nat}(V:Vec (K:=K) n→Prop)(gamma:K→Vec (K:=K) n)(D t0 a b:K)
 (hD:0<D)(hgamma:CurveLip gamma D)(ha:0≤a)(hat:a<t0)(htb:t0<b)(hb:b≤1)
 (hB0:Boundary V (gamma a))(hB1:Boundary V (gamma b))(hV:∀t,a<t→t<b→V (gamma t)):
 let psi:=fun t=>gamma (a+(b-a)*t)
 let D':=(b-a)*D
 let t':=(t0-a)/(b-a)
 0<D'∧CurveLegal V psi∧CurveLip psi D'∧Boundary V (psi 0)∧Boundary V (psi 1)∧
 0<t'∧t'<1∧psi t'=gamma t0:=by
 dsimp only
 let d:=b-a
 have hd:0<d:=by unfold d;grind
 have h0:a+d*0=a:=by grind
 have h1:a+d*1=b:=by unfold d;grind
 have ht':0<(t0-a)/d:=positive_div _ _ (by grind) hd
 have ht1':(t0-a)/d<1:=by
   by_cases h:(t0-a)/d<1
   · exact h
   · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:1≤(t0-a)/d) (by grind:0≤d)
     have he:(t0-a)/d*d=t0-a:=by grind
     rw[he] at hm;unfold d at hm;grind
 have htp:a+d*((t0-a)/d)=t0:=by grind
 have hInterior:∀t:K,0<t→t<1→V (gamma (a+d*t)):=by
   intro t ht0 ht1
   have h:=OrderedRing.mul_pos hd ht0
   have hh:=OrderedRing.mul_lt_mul_of_pos_left ht1 hd
   exact hV _ (by grind) (by unfold d at hh;grind)
 refine ⟨OrderedRing.mul_pos hd hD,⟨?_,?_,hInterior⟩,curve_affine_lip gamma D (by grind) hgamma a b ha (by grind) hb,?_,?_,ht',ht1',?_⟩
 · change Closure V (gamma (a+d*0));rw[h0];exact hB0.1
 · change Closure V (gamma (a+d*1));rw[h1];exact hB1.1
 · rw[h0];exact hB0
 · rw[h1];exact hB1
 · rw[htp]
theorem product_tight_from_scalar_paths {n k:Nat}(U:Vec (K:=K) n→Prop)(V:Vec (K:=K) (n+(k+1))→Prop)
 (hV:OpenSet V)(A B:K)(hAB:A≤B)(hBound:∀z,Closure V z→Cube A B z)
 (hProj:∀z,V z→U (takeV (n:=n) (k:=k+1) z))(f:Vec (K:=K) n→K)(Lf:Vec (K:=K) n→K)
 (L:K)(hL:0≤L)(hfG:GlobalLip (Closure U) (scalarMap f) L)(hf:∀x,U x→ExactLip U (scalarMap f) x (Lf x))
 (hFlow:∀x,U x→0<Lf x→SaturatingPath U (scalarMap f) Lf x):
 TightMap (Closure V) V (Boundary V) (productMap (n:=n) (k:=k+1) f) (productProfile Lf):=by
 classical
 have hG:=product_global U V hProj f L hL hfG
 have hExact:=product_local_exact U V hV hProj f Lf hf
 apply arbitrary_path_tight_criterion V (productMap f) (productProfile Lf) (L+1) (by grind) hG hExact
 intro z hz _
 let x:=takeV (n:=n) (k:=k+1) z
 let w:=dropV (n:=n) (k:=k+1) z
 have hzj:joinV x w=z:=join_take_drop z
 have hx:U x:=hProj z hz
 by_cases hLf:Lf x≤1
 · let M:=B-A+1
   have hM:0<M:=by unfold M;grind
   let G:=fun t:K=>joinV x (shift w 0 ((2*t-1)*M))
   let D:=2*M
   have hD:0<D:=by unfold D;grind
   have hGL:CurveLip G D:=by
     intro s t hs hst ht
     unfold G
     rw[distance_join_fixed_left,shift_distance_linear]
     · unfold D;grind
     · have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:2*s-1≤2*t-1) (by grind:0≤M);grind
   have hGc:G (1/2)=z:=by
     unfold G
     have he:(2*(1/2)-1)*M=(0:K):=by grind
     rw[he]
     have hsh:shift w 0 0=w:=by funext i;unfold shift;split <;> grind
     rw[hsh,hzj]
   have hzCube:=hBound z (closure_inside V z hz)
   have hw0:A≤w 0∧w 0≤B:=hzCube (Fin.natAdd n 0)
   have hG0:¬V (G 0):=by
     intro h
     have hc:=hBound (G 0) (closure_inside V _ h) (Fin.natAdd n 0)
     change A≤(G 0) (Fin.natAdd n 0)∧_ at hc
     have he':(G 0) (Fin.natAdd n 0)=w 0-M:=by
       unfold G joinV;rw[Fin.addCases_right];unfold shift;rw[if_pos rfl];grind
     rw[he'] at hc;unfold M at hc;grind
   have hG1:¬V (G 1):=by
     intro h
     have hc:=hBound (G 1) (closure_inside V _ h) (Fin.natAdd n 0)
     have he':(G 1) (Fin.natAdd n 0)=w 0+M:=by
       unfold G joinV;rw[Fin.addCases_right];unfold shift;rw[if_pos rfl];grind
     rw[he'] at hc;unfold M at hc;grind
   obtain ⟨a,b,ha,hat,htb,hb,hB0,hB1,hInside⟩:=curve_both_exits V hV G D (by grind) hGL (1/2) (by grind) (by grind) (by rw[hGc];exact hz) hG0 hG1
   let psi:=fun t=>G (a+(b-a)*t)
   let D':=(b-a)*D
   let t':=((1/2:K)-a)/(b-a)
   obtain ⟨hD',hLegal,hLip,hP0,hP1,ht0,ht1,htx⟩:=affine_restrict_exit_data V G D (1/2) a b hD hGL ha hat htb hb hB0 hB1 hInside
   change psi t'=G (1/2) at htx
   rw[hGc] at htx
   have hProf:∀t:K,productProfile Lf (G t)=1:=by
     intro t;unfold productProfile G;rw[take_join]
     unfold raised
     rw[if_pos hLf]
   have hzProf:productProfile Lf z=1:=by rw[←hGc,hProf]
   have hI:upperIntegral (fun t=>productProfile Lf (psi t))=1:=by
     have he:(fun t=>productProfile Lf (psi t))=fun _=>1:=by funext t;exact hProf _
     rw[he,upper_integral_constant 1 (by grind)]
   have hPdist:distance (productMap f (G a)) (productMap f (G b))=D':=by
     unfold G;rw[product_join,product_join,distance_join_fixed_left,shift_distance_linear]
     · unfold D' D;grind
     · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:2*a-1≤2*b-1) (by grind:0≤M);grind
   have hP0':psi 0=G a:=by
     unfold psi
     have he:a+(b-a)*0=a:=by grind
     rw[he]
   have hP1':psi 1=G b:=by
     unfold psi
     have he:a+(b-a)*1=b:=by grind
     rw[he]
   refine ⟨psi,D',t',hD',hLegal,hLip,hP0,hP1,ht0,ht1,htx,?_,?_⟩
   · intro t _ _;rw[hzProf];unfold psi;rw[hProf];grind
   · rw[hI,hP0',hP1',hPdist];grind
 · have hLf':1<Lf x:=by grind
   obtain ⟨gamma,D,t0,hD,hlegal,hgamma,hB0,hB1,ht0,ht1,htx,hmon,hSat⟩:=hFlow x hx (by grind)
   let G:=fun t=>joinV (gamma t) w
   have hGL:CurveLip G D:=lifted_curve_lip gamma D hgamma w
   have hGc:G t0=z:=by unfold G;rw[htx,hzj]
   have hG0:¬V (G 0):=by
     intro h
     have hU:=hProj _ h
     unfold G at hU;rw[take_join] at hU
     exact hB0.2 hU
   have hG1:¬V (G 1):=by
     intro h
     have hU:=hProj _ h
     unfold G at hU;rw[take_join] at hU
     exact hB1.2 hU
   obtain ⟨a,b,ha,hat,htb,hb,hA0,hA1,hInside⟩:=curve_both_exits V hV G D (by grind) hGL t0 ht0 ht1 (by rw[hGc];exact hz) hG0 hG1
   let psi:=fun t=>G (a+(b-a)*t)
   let D':=(b-a)*D
   let t':=(t0-a)/(b-a)
   obtain ⟨hD',hLegal,hLip,hP0,hP1,ht0',ht1',htx'⟩:=affine_restrict_exit_data V G D t0 a b hD hGL ha hat htb hb hA0 hA1 hInside
   change psi t'=G t0 at htx'
   rw[hGc] at htx'
   have hzProf:productProfile Lf z=Lf x:=by
     unfold productProfile raised;change (if Lf x≤1 then 1 else Lf x)=Lf x;rw[if_neg hLf]
   have hProf:∀t:K,0<t→t<1→productProfile Lf (psi t)=Lf (gamma (a+(b-a)*t)):=by
     intro t ht0'' ht1''
     have hd:0<b-a:=by grind
     have ht0''':0<a+(b-a)*t:=by have:=OrderedRing.mul_pos hd ht0'';grind
     have ht1''':a+(b-a)*t<1:=by have:=OrderedRing.mul_lt_mul_of_pos_left ht1'' hd;grind
     have h:=hmon _ ht0''' ht1'''
     unfold psi G productProfile;rw[take_join]
     unfold raised
     rw[if_neg (by grind)]
   have hBound':∀t,U t→Lf t≤L:=fun t ht=>(exact_lip_global_bound U (scalarMap f) Lf L hL hfG hf t ht).2
   have hrho:∃C,UpperCost (fun t=>Lf (gamma (a+(b-a)*t))) 0 1 C:=⟨L,constant_upper_cost _ L hL (fun t ht0'' ht1''=>by
     have hd:0<b-a:=by grind
     have h0:0<a+(b-a)*t:=by have:=OrderedRing.mul_pos hd ht0'';grind
     have h1:a+(b-a)*t<1:=by have:=OrderedRing.mul_lt_mul_of_pos_left ht1'' hd;grind
     exact hBound' _ (hlegal.2.2 _ h0 h1))⟩
   have hI:=upper_integral_interior_congr (fun t=>Lf (gamma (a+(b-a)*t))) (fun t=>productProfile Lf (psi t)) hrho
     (fun t ht0'' ht1''=>(hProf t ht0'' ht1'').symm)
   have hSub:=saturated_path_affine_subinterval U (scalarMap f) L D hL hD hfG gamma hlegal hgamma Lf hf hSat a b ha (by grind) hb
   have hPdist:distance (productMap f (G a)) (productMap f (G b))=distance (scalarMap f (gamma a)) (scalarMap f (gamma b)):=by
     unfold G;rw[product_join,product_join,distance_join_fixed]
   have hP0':psi 0=G a:=by
     unfold psi
     have he:a+(b-a)*0=a:=by grind
     rw[he]
   have hP1':psi 1=G b:=by
     unfold psi
     have he:a+(b-a)*1=b:=by grind
     rw[he]
   refine ⟨psi,D',t',hD',hLegal,hLip,hP0,hP1,ht0',ht1',htx',?_,?_⟩
   · intro t ht0'' ht1''
     rw[hzProf,hProf t ht0'' ht1'']
     have hd:0<b-a:=by grind
     have h0:0<a+(b-a)*t:=by have:=OrderedRing.mul_pos hd ht0'';grind
     have h1:a+(b-a)*t<1:=by have:=OrderedRing.mul_lt_mul_of_pos_left ht1'' hd;grind
     exact hmon _ h0 h1
   · rw[←hI,hP0',hP1',hPdist]
     exact (by unfold D' at *;grind only)
#print axioms SmartFan.product_tight_from_scalar_paths
end Field
end SmartFan
