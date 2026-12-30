import SmartNetworkGlueComplete
namespace SmartPathCriterion
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential SmartNetworkContinuousGlue SmartNetworkIntegralSymm
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] in
theorem upper_cost_refine (r:K→K)(a b C:K)(h:UpperCost r a b C)(t:K)(hat:a≤t)(htb:t≤b):
 ∃C1 C2,UpperCost r a t C1∧UpperCost r t b C2∧C1+C2=C:=by
 induction h with
 | nil a=>
   have ht:t=a:=by grind
   rw[ht]
   exact ⟨0,0,UpperCost.nil _,UpperCost.nil _,by grind⟩
 | cons a u b c S hau hub hc hB hRest ih=>
   by_cases h:t≤u
   · let C1:=c*(t-a)
     let C2:=c*(u-t)+S
     have h1:=UpperCost.cons (r:=r) a t t c 0 hat (by grind) hc (fun x hx0 hx1=>hB x hx0 (by grind)) (UpperCost.nil _)
     have he:c*(t-a)+0=C1:=by unfold C1;grind
     rw[he] at h1
     have h2:UpperCost r t b C2:=UpperCost.cons t u b c S h hub hc (fun x hx0 hx1=>hB x (by grind) hx1) hRest
     exact ⟨C1,C2,h1,h2,by unfold C1 C2;grind⟩
   · obtain ⟨C1,C2,h1,h2,he⟩:=ih (by grind) htb
     have h1':UpperCost r a t (c*(u-a)+C1):=UpperCost.cons a u t c C1 hau (by grind) hc hB h1
     exact ⟨c*(u-a)+C1,C2,h1',h2,by grind⟩
omit [CompleteOrder K] in
theorem upper_cost_monotone (r s:K→K)(a b C:K)(h:UpperCost s a b C)(hLe:∀t,a<t→t<b→r t≤s t):
 UpperCost r a b C:=by
 induction h with
 | nil=>exact UpperCost.nil _
 | cons a t b c C hat htb hc hB hRest ih=>
   exact UpperCost.cons a t b c C hat htb hc (fun x hx0 hx1=>by have h1:=hLe x hx0 (by grind);have h2:=hB x hx0 hx1;grind)
     (ih (fun x hx0 hx1=>hLe x (by grind) hx1))
omit [CompleteOrder K] in
theorem upper_cost_uniform_gap (r s:K→K)(a b C e:K)(_he:0≤e)(h:UpperCost s a b C)
 (hGap:∀t,a<t→t<b→r t+e≤s t)(hR:∀t,a<t→t<b→0≤r t):
 UpperCost r a b (C-e*(b-a)):=by
 induction h with
 | nil a=>
   have hh:0-e*(a-a)=0:=by grind
   rw[hh];exact UpperCost.nil _
 | cons a t b c C hat htb hc hB hRest ih=>
   have hrest':UpperCost r t b (C-e*(b-t)):=ih (fun x hx0 hx1=>hGap x (by grind) hx1) (fun x hx0 hx1=>hR x (by grind) hx1)
   by_cases h:a=t
   · have heq:c*(t-a)+C-e*(b-a)=C-e*(b-t):=by grind
     rw[heq,h];exact hrest'
   · have hmid:a<(a+t)/2∧(a+t)/2<t:=by grind
     have hce:0≤c-e:=by
       have hG:=hGap ((a+t)/2) hmid.1 (by have:=hmid.2;grind)
       have hS:=hB ((a+t)/2) hmid.1 hmid.2
       have hR':=hR ((a+t)/2) hmid.1 (by have:=hmid.2;grind)
       grind
     have hnew:∀x,a<x→x<t→r x≤c-e:=by
       intro x hx0 hx1;have h1:=hGap x hx0 (by grind);have h2:=hB x hx0 hx1;grind
     have h:=UpperCost.cons a t b (c-e) (C-e*(b-t)) hat htb hce hnew hrest'
     have heq:(c-e)*(t-a)+(C-e*(b-t))=c*(t-a)+C-e*(b-a):=by grind
     rw[heq] at h;exact h
theorem upper_integral_strict_gap (r s:K→K)(M:K)(hM:0≤M)
 (hs:∀t:K,0<t→t<1→0≤r t∧r t≤s t∧s t≤M)
 (a b e:K)(ha:0≤a)(hab:a<b)(hb:b≤1)(he:0<e)
 (hGap:∀t,a<t→t<b→r t+e≤s t):
 upperIntegral r+e*(b-a)≤upperIntegral s:=by
 have hnR:∃C,UpperCost r 0 1 C:=⟨M,constant_upper_cost r M hM (fun t ht0 ht1=>by have h:=hs t ht0 ht1;grind)⟩
 have hnS:∃C,UpperCost s 0 1 C:=⟨M,constant_upper_cost s M hM (fun t ht0 ht1=>(hs t ht0 ht1).2.2)⟩
 have hR:=upper_integral_spec r hnR
 have hS:=upper_integral_spec s hnS
 apply hS.2.2
 intro C hC
 obtain ⟨Cl,Cr,hCl,hCr,hCeq⟩:=upper_cost_refine s 0 1 C hC a ha (by grind)
 obtain ⟨Cm,Ch,hCm,hCh,hCrEq⟩:=upper_cost_refine s a 1 Cr hCr b (by grind) hb
 have hl:=upper_cost_monotone r s 0 a Cl hCl (fun t ht0 ht1=>(hs t ht0 (by grind)).2.1)
 have hh:=upper_cost_monotone r s b 1 Ch hCh (fun t ht0 ht1=>(hs t (by grind) ht1).2.1)
 have hm:=upper_cost_uniform_gap r s a b Cm e (by grind) hCm hGap (fun t ht0 ht1=>(hs t (by grind) (by grind)).1)
 have hc:=upper_cost_append r 0 a 1 Cl (Cm-e*(b-a)+Ch) hl (upper_cost_append r a b 1 _ _ hm hh)
 have heq:Cl+(Cm-e*(b-a)+Ch)=C-e*(b-a):=by grind
 rw[heq] at hc
 have h:=hR.2.1 _ hc
 grind
#print axioms SmartPathCriterion.upper_integral_strict_gap
def CurveLegal {n:Nat}(U:Vec (K:=K) n→Prop)(gamma:K→Vec (K:=K) n):Prop:=
 Closure U (gamma 0)∧Closure U (gamma 1)∧∀t:K,0<t→t<1→U (gamma t)
def CurveLip {n:Nat}(gamma:K→Vec (K:=K) n)(D:K):Prop:=
 ∀s t:K,0≤s→s≤t→t≤1→distance (gamma s) (gamma t)≤D*(t-s)
omit [CompleteOrder K] in
theorem curve_closed {n:Nat}(U:Vec (K:=K) n→Prop)(gamma:K→Vec (K:=K) n)(h:CurveLegal U gamma)
 (t:K)(ht0:0≤t)(ht1:t≤1):Closure U (gamma t):=by
 by_cases hz:t=0
 · rw[hz];exact h.1
 · by_cases ho:t=1
   · rw[ho];exact h.2.1
   · exact closure_inside _ _ (h.2.2 t (by grind) (by grind))
theorem curve_global_step {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L D:K)(hL:0≤L)(_hD:0≤D)(hG:GlobalLip (Closure U) f L)
 (gamma:K→Vec (K:=K) n)(hlegal:CurveLegal U gamma)(hgamma:CurveLip gamma D)
 (a s t:K)(hs0:0≤s)(hst:s≤t)(ht1:t≤1):
 distance (f (gamma a)) (f (gamma t))-distance (f (gamma a)) (f (gamma s))≤L*D*(t-s):=by
 have ht:=distance_triangle (f (gamma a)) (f (gamma s)) (f (gamma t))
 have h:=global_distance_bound (Closure U) f L hL hG (gamma s) (gamma t) (curve_closed U gamma hlegal s hs0 (by grind)) (curve_closed U gamma hlegal t (by grind) ht1)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left (hgamma s t hs0 hst ht1) hL
 grind
theorem curve_interval_bound {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L D:K)(hL:0≤L)(hD:0≤D)(hG:GlobalLip (Closure U) f L)
 (gamma:K→Vec (K:=K) n)(hlegal:CurveLegal U gamma)(hgamma:CurveLip gamma D)
 (a b c:K)(ha:0≤a)(hab:a≤b)(hb:b≤1)(hc:0≤c)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))
 (hBound:∀t,a<t→t<b→Lf (gamma t)≤c):
 distance (f (gamma a)) (f (gamma b))≤c*(b-a)*D:=by
 let g:=fun t=>distance (f (gamma a)) (f (gamma t))
 have hga:g a=0:=distance_self _
 have hgB:∀s t,a≤s→s≤t→t≤b→g t-g s≤(L*D)*(t-s):=fun s t hs hst ht=>curve_global_step U f L D hL hD hG gamma hlegal hgamma a s t (by grind) hst (by grind)
 by_cases he:a=b
 · rw[he,distance_self];grind
 by_cases h:g b≤c*(b-a)*D
 · exact h
 · let gap:=g b-c*(b-a)*D
   have hgap:0<gap:=by unfold gap;grind
   have hLD:0≤L*D:=OrderedRing.mul_nonneg hL hD
   have hd:0≤(b-a)*D:=OrderedRing.mul_nonneg (by grind) hD
   let eps:=gap/(4*((b-a)*D+1))
   have heps:0<eps:=positive_div _ _ hgap (by grind)
   let c':=c+eps
   have hc':0≤c':=by unfold c';grind
   have hcd:0≤c'*D:=OrderedRing.mul_nonneg hc' hD
   let δ0:=gap/(4*(L*D+1))
   have hδ0:0<δ0:=positive_div _ _ hgap (by grind)
   obtain ⟨δ,hδ,hδb,hδgap⟩:=minpos ((b-a)/2) δ0 (by exact positive_div _ _ (by grind) (by grind)) hδ0
   let a':=a+δ
   have haa':a<a':=by unfold a';grind
   have ha'b:a'<b:=by unfold a';grind
   have hloc:∀t,a'≤t→t<b→∃r:K,0<r∧∀s,t≤s→s≤b→s<t+r→g s-g t≤(c'*D)*(s-t):=by
     intro t ht ht'
     have ht0:0<t:=by grind
     have ht1:t<1:=by grind
     have htu:=hlegal.2.2 t ht0 ht1
     have htl:=hBound t (by grind) ht'
     obtain ⟨r,hr,hlocal⟩:=(hExact _ htu).2.1 c' (by unfold c';grind)
     let r0:=r/(D+1)
     have hr0:0<r0:=positive_div _ _ hr (by grind)
     obtain ⟨r',hr',hr'a,hr'b⟩:=minpos r0 (b-t) hr0 (by grind)
     refine ⟨r',hr',?_⟩
     intro s hts hsb hsr
     have hs0:0<s:=by grind
     have hs1:s<1:=by grind
     have hsu:=hlegal.2.2 s hs0 hs1
     have hrt:distSq (gamma t) (gamma t)<r*r:=by rw[distSq_same];exact OrderedRing.mul_pos hr hr
     have hdist:=hgamma t s (by grind) hts (by grind)
     have hrs:distSq (gamma s) (gamma t)<r*r:=by
       have h1:0≤s-t:=by grind
       have h2:s-t<r0:=by grind
       have hm:=OrderedRing.mul_lt_mul_of_pos_right h2 (by grind:0<D+1)
       have heq:r0*(D+1)=r:=by unfold r0;grind
       rw[heq] at hm
       have hp:=OrderedRing.mul_nonneg h1 hD
       have hd':(s-t)*D<r:=by grind
       apply (distance_lt_sq_iff _ _ r hr).mp
       rw[distance_symm];grind
     have h:=hlocal _ _ htu hsu hrt hrs
     have hbound:distance (f (gamma t)) (f (gamma s))≤c'*(s-t)*D:=by
       apply (distance_le_iff _ _ _ (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hc' (by grind)) hD)).mpr
       have hh:=square_mono _ _ (distance_spec (gamma t) (gamma s)).1 hdist
       rw[(distance_spec (gamma t) (gamma s)).2] at hh
       have hm:=OrderedRing.mul_le_mul_of_nonneg_left hh (sq_nonneg c')
       grind
     have ht:=distance_triangle (f (gamma a)) (f (gamma t)) (f (gamma s))
     unfold g;grind
   have hsub:=interval_local_to_global g a' b (c'*D) (L*D) (by grind) hcd hLD
      (fun s t hs hst ht=>hgB s t (by grind) hst ht) hloc
   have hhead:=hgB a a' (by grind) (by grind) (by grind)
   rw[hga] at hhead
   have heq:eps*(4*((b-a)*D+1))=gap:=by unfold eps;grind
   have hδeq:δ0*(4*(L*D+1))=gap:=by unfold δ0;grind
   have hεterm:=OrderedRing.mul_nonneg (by grind:0≤eps) hd
   have hδterm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:δ≤δ0) hLD
   have hεmax:eps*((b-a)*D)≤gap/4:=by grind only
   have hδmax:δ*(L*D)≤gap/4:=by grind only
   have hrest:0≤δ*D:=OrderedRing.mul_nonneg (by grind) hD
   have hrest2:=OrderedRing.mul_nonneg hrest hc'
   have hhead':g a'≤δ*(L*D):=by unfold a' at hhead;grind only
   have hsub':g b-g a'≤(c+eps)*D*(b-a-δ):=by unfold c' a' at hsub;grind only
   have hcomb:g b≤c*(b-a)*D+δ*(L*D)+eps*((b-a)*D):=by grind only
   have hcontr:g b≤c*(b-a)*D+gap/2:=by grind only
   unfold gap at hcontr;grind only
theorem curve_cost_dominates {n d:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)
 (f:Vec (K:=K) n→Vec (K:=K) d)(L D:K)(hL:0≤L)(hD:0≤D)(hG:GlobalLip (Closure U) f L)
 (gamma:K→Vec (K:=K) n)(hlegal:CurveLegal U gamma)(hgamma:CurveLip gamma D)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))(hBound:∀u,U u→Lf u≤rho u)
 (a b C:K)(h:UpperCost (fun t=>rho (gamma t)) a b C)(ha:0≤a)(hb:b≤1):
 distance (f (gamma a)) (f (gamma b))≤C*D:=by
 induction h with
 | nil=>rw[distance_self];grind
 | cons a t b c C hat htb hc hupper hrest ih=>
   have h1:=curve_interval_bound U f L D hL hD hG gamma hlegal hgamma a t c ha hat (by grind) hc Lf hExact
     (fun s hs hst=>by have h1:=hBound _ (hlegal.2.2 s (by grind) (by grind));have h2:=hupper s hs hst;grind)
   have h2:=ih (by grind) hb
   have htri:=distance_triangle (f (gamma a)) (f (gamma t)) (f (gamma b))
   grind
theorem curve_upper_bound {n d:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)
 (f:Vec (K:=K) n→Vec (K:=K) d)(L M D:K)(hL:0≤L)(hM:0≤M)(hD:0<D)(hG:GlobalLip (Closure U) f L)
 (gamma:K→Vec (K:=K) n)(hlegal:CurveLegal U gamma)(hgamma:CurveLip gamma D)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))(hBound:∀u,U u→Lf u≤rho u)
 (hRho:∀u,U u→rho u≤M):
 distance (f (gamma 0)) (f (gamma 1))≤upperIntegral (fun t=>rho (gamma t))*D:=by
 let r:=fun t=>rho (gamma t)
 have hne:∃C,UpperCost r 0 1 C:=⟨M,constant_upper_cost r M hM (fun t ht0 ht1=>hRho _ (hlegal.2.2 t ht0 ht1))⟩
 have hi:=upper_integral_spec r hne
 let S:=distance (f (gamma 0)) (f (gamma 1))
 have hl:∀C,UpperCost r 0 1 C→S/D≤C:=by
   intro C hC
   have hh:=curve_cost_dominates U rho f L D hL (by grind) hG gamma hlegal hgamma Lf hExact hBound 0 1 C hC (by grind) (by grind)
   have he:(S/D)*D=S:=by grind
   by_cases h:S/D≤C
   · exact h
   · have hm:=OrderedRing.mul_lt_mul_of_pos_right (by grind:C<S/D) hD
     rw[he] at hm;change S≤C*D at hh;grind
 have hll:=hi.2.2 (S/D) hl
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right hll (by grind:0≤D)
 have he:(S/D)*D=S:=by grind
 rw[he] at hh
 exact hh
#print axioms SmartPathCriterion.curve_upper_bound
theorem curve_near_parameter {n:Nat}(gamma:K→Vec (K:=K) n)(D:K)(hD:0≤D)(hgamma:CurveLip gamma D)
 (r:K)(hr:0<r)(s t:K)(hs0:0≤s)(hs1:s≤1)(ht0:0≤t)(ht1:t≤1)
 (h1: -(r/(D+1))<s-t)(h2:s-t<r/(D+1)):
 distSq (gamma s) (gamma t)<r*r:=by
 let δ:=r/(D+1)
 have hd:δ*(D+1)=r:=by unfold δ;grind
 apply (distance_lt_sq_iff _ _ r hr).mp
 by_cases h:t≤s
 · have hDist:=hgamma t s ht0 h hs1
   have hmul:=OrderedRing.mul_lt_mul_of_pos_right h2 (by grind:0<D+1)
   change (s-t)*(D+1)<δ*(D+1) at hmul
   rw[hd] at hmul
   rw[distance_symm];grind
 · have hh:s≤t:=by grind
   have hDist:=hgamma s t hs0 hh ht1
   have hmul:=OrderedRing.mul_lt_mul_of_pos_right (by grind:t-s<δ) (by grind:0<D+1)
   rw[hd] at hmul;grind
def SaturatingPath {n d:Nat}(U:Vec (K:=K) n→Prop)(u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K)(x:Vec (K:=K) n):Prop:=
 ∃(gamma:K→Vec (K:=K) n)(D t0:K),0<D∧CurveLegal U gamma∧CurveLip gamma D∧
 Boundary U (gamma 0)∧Boundary U (gamma 1)∧0<t0∧t0<1∧gamma t0=x∧
 (∀t:K,0<t→t<1→Lu x≤Lu (gamma t))∧
 upperIntegral (fun t=>Lu (gamma t))*D≤distance (u (gamma 0)) (u (gamma 1))
theorem arbitrary_path_tight_criterion {n d:Nat}(U:Vec (K:=K) n→Prop)
 (u:Vec (K:=K) n→Vec (K:=K) d)(Lu:Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hG:GlobalLip (Closure U) u L)(hu:∀x,U x→ExactLip U u x (Lu x))
 (hPath:∀x,U x→0<Lu x→SaturatingPath U u Lu x):
 TightMap (Closure U) U (Boundary U) u Lu:=by
 intro hT
 obtain ⟨v,Lv,⟨⟨Cv,hCv,hvG⟩,hvbd,hvL⟩,ht⟩:=hT
 obtain ⟨r,q,hr,hq,hrq⟩:=ht
 classical
 let s:K:=(r+q)/2
 have hs1:r<s:=by unfold s;grind
 have hs2:s<q:=by unfold s;grind
 have hs:0<s:=by have:=hr.1;grind
 have hex:∃x,U x∧Lv x<Lu x∧s<Lu x:=by
   by_cases h:∃x,U x∧Lv x<Lu x∧s<Lu x
   · exact h
   · have hh:∀z,(∃x,U x∧Lv x<Lu x∧z=Lu x)→z≤s:=by
       rintro z ⟨x,hx,hlt,he⟩
       by_cases hl:Lu x≤s
       · grind
       · exact False.elim (h ⟨x,hx,hlt,by grind⟩)
     have hcontr:=hq.2.2 s (by grind) hh;grind
 obtain ⟨x,hx,hvl,hlu⟩:=hex
 obtain ⟨gamma,D,t0,hD,hlegal,hgamma,hB0,hB1,ht0,ht1,htx,hmon,hSat⟩:=hPath x hx (by grind)
 have hRhoU:=exact_lip_global_bound U u Lu L hL hG hu
 have hRhoV:=exact_lip_global_bound U v Lv Cv hCv hvG hvL
 have hm:∀t:K,0<t→t<1→0≤Lv (gamma t)∧Lv (gamma t)≤Lu (gamma t)∧Lu (gamma t)≤L:=by
   intro t ht0 ht1
   have htU:=hlegal.2.2 t ht0 ht1
   have hmono:=hmon t ht0 ht1
   refine ⟨(hRhoV _ htU).1,?_,(hRhoU _ htU).2⟩
   by_cases h:Lv (gamma t)≤Lu (gamma t)
   · exact h
   · have hbad:=hr.2.1 (Lv (gamma t)) ⟨gamma t,htU,by grind,rfl⟩
     grind
 let c:=(Lv x+Lu x)/2
 let e:=Lu x-c
 have hc:Lv x<c:=by unfold c;grind
 have he:0<e:=by unfold e c;grind
 obtain ⟨radius,hRadius,hNear⟩:=exact_lip_USC U v Lv hvL x hx c hc
 let δ:=radius/(D+1)
 have hδ:0<δ:=positive_div _ _ hRadius (by grind)
 obtain ⟨a,ha,haδ,hat0⟩:=minpos δ t0 hδ ht0
 obtain ⟨b,hb,hba,hbt1⟩:=minpos a (1-t0) ha (by grind)
 have hgap:∀t,t0-b<t→t<t0+b→Lv (gamma t)+e≤Lu (gamma t):=by
   intro t htlo hthi
   have h0:0<t:=by grind
   have h1:t<1:=by grind
   have hd:=curve_near_parameter gamma D (by grind) hgamma radius hRadius t t0 (by grind) (by grind) (by grind) (by grind) (by unfold δ at haδ;grind) (by unfold δ at haδ;grind)
   rw[htx] at hd
   have hR:=hNear (gamma t) (hlegal.2.2 t h0 h1) hd
   have hMon:=hmon t h0 h1
   unfold e;grind
 have hStrict:=upper_integral_strict_gap (fun t=>Lv (gamma t)) (fun t=>Lu (gamma t)) L hL hm (t0-b) (t0+b) e (by grind) (by grind) (by grind) he hgap
 have hV:=curve_upper_bound U Lv v Cv Cv D hCv hCv hD hvG gamma hlegal hgamma Lv hvL (fun _ _=>by grind) (fun y hy=>(hRhoV y hy).2)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hStrict (by grind:0≤D)
 rw[←hvbd _ hB0,←hvbd _ hB1] at hV
 have hpos:=OrderedRing.mul_pos he (by grind:0<(t0+b)-(t0-b))
 have hpos':=OrderedRing.mul_pos hpos hD
 grind only
#print axioms SmartPathCriterion.arbitrary_path_tight_criterion
end Field
end SmartPathCriterion
