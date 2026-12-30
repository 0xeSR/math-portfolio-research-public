import SmartNetworkAllImages
namespace SmartNetworkIntegralSymm
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] in
theorem upper_cost_append (r:K→K)(a b c C D:K)(h:UpperCost r a b C)(g:UpperCost r b c D):UpperCost r a c (C+D):=by
 induction h with
 | nil=>
   have he:0+D=D:=by grind
   rw[he];exact g
 | cons a t b w W hat htb hw hbound hrest ih=>
   have hh:=UpperCost.cons a t c w (W+D) hat (by have:=upper_cost_order r b c D g;grind) hw hbound (ih g)
   have he:w*(t-a)+(W+D)=w*(t-a)+W+D:=by grind
   rw[he] at hh;exact hh
omit [CompleteOrder K] in
theorem upper_cost_reverse (r:K→K)(a b C:K)(h:UpperCost r a b C):
 UpperCost (fun t=>r (1-t)) (1-b) (1-a) C:=by
 induction h with
 | nil=>exact UpperCost.nil _
 | cons a t b w W hat htb hw hbound hrest ih=>
   let r':=fun t=>r (1-t)
   have hB:∀s,1-t<s→s<1-a→r' s≤w:=by
     intro s hs hs';unfold r';exact hbound (1-s) (by grind) (by grind)
   have th:=UpperCost.cons (r:=r') (1-t) (1-a) (1-a) w 0 (by grind) (by grind) hw hB (UpperCost.nil _)
   have he:w*((1-a)-(1-t))+0=w*(t-a):=by grind
   rw[he] at th
   have ht:=upper_cost_append r' (1-b) (1-t) (1-a) W (w*(t-a)) ih th
   have he':W+w*(t-a)=w*(t-a)+W:=by grind
   rw[he'] at ht;exact ht
theorem upper_integral_reverse (r:K→K)(hne:∃C,UpperCost r 0 1 C):
 upperIntegral (fun t=>r (1-t))=upperIntegral r:=by
 let r':=fun t=>r (1-t)
 have heq:∀C,UpperCost r 0 1 C↔UpperCost r' 0 1 C:=by
   intro C
   constructor
   · intro h
     have hrev:=upper_cost_reverse r 0 1 C h
     have h1:(1:K)-1=0:=by grind
     have h2:(1:K)-0=1:=by grind
     rw[h1,h2] at hrev;exact hrev
   · intro h
     have hrev:=upper_cost_reverse r' 0 1 C h
     have h1:(1:K)-1=0:=by grind
     have h2:(1:K)-0=1:=by grind
     rw[h1,h2] at hrev
     have hf:(fun t=>r' (1-t))=r:=by
       funext t
       unfold r'
       have he:1-(1-t)=t:=by grind
       rw[he]
     rw[hf] at hrev;exact hrev
 obtain ⟨C,hC⟩:=hne
 have hn':∃C,UpperCost r' 0 1 C:=⟨C,(heq C).mp hC⟩
 have hL:=upper_integral_spec r ⟨C,hC⟩
 have hR:=upper_integral_spec r' hn'
 have hl:upperIntegral r≤upperIntegral r':=hR.2.2 _ (fun C hC=>hL.2.1 _ ((heq C).mpr hC))
 have hr:upperIntegral r'≤upperIntegral r:=hL.2.2 _ (fun C hC=>hR.2.1 _ ((heq C).mp hC))
 grind
theorem arc_upper_integral_symmetric {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hBound:∀x,U x→rho x≤L)(x y:Vec (K:=K) n)(hs:Legal U (x,y)):
 arcUpperIntegral rho y x=arcUpperIntegral rho x y:=by
 let r:=fun t=>rho (linePath x y t)
 have hne:∃C,UpperCost r 0 1 C:=⟨L,constant_upper_cost r L hL (fun t ht0 ht1=>hBound _ (hs.2.2 t ht0 ht1))⟩
 have hh:=upper_integral_reverse r hne
 unfold arcUpperIntegral
 rw[distance_symm y x]
 have he:(fun t=>rho (linePath y x t))=(fun t=>r (1-t)):=by funext t;rw[SmartNetworkSegments.line_reverse]
 rw[he,hh]
#print axioms SmartNetworkIntegralSymm.arc_upper_integral_symmetric
noncomputable def cellSup (r:K→K)(a b:K):K:=by
 classical
 exact if h:(∃t:K,a≤t∧t≤b)∧(∃M:K,∀t,a≤t→t≤b→r t≤M) then
   Classical.choose (CompleteOrder.supremum (fun v=>∃t,a≤t∧t≤b∧v=r t)
     (by obtain ⟨t,ht⟩:=h.1;exact ⟨r t,t,ht.1,ht.2,rfl⟩)
     (by obtain ⟨M,hM⟩:=h.2;exact ⟨M,by rintro v ⟨t,ha,hb,rfl⟩;exact hM t ha hb⟩))
   else 0
theorem cellSup_spec (r:K→K)(a b:K)(hab:a≤b)(M:K)(hM:∀t:K,a≤t→t≤b→0≤r t∧r t≤M):
 0≤cellSup r a b∧(∀t:K,a≤t→t≤b→r t≤cellSup r a b)∧
 (∀c:K,(∀t:K,a≤t→t≤b→r t≤c)→cellSup r a b≤c):=by
 classical
 have h:(∃t:K,a≤t∧t≤b)∧(∃M:K,∀t,a≤t→t≤b→r t≤M):=⟨⟨a,by grind,hab⟩,⟨M,fun t ha hb=>(hM t ha hb).2⟩⟩
 unfold cellSup
 rw[dif_pos h]
 have hs:=Classical.choose_spec (CompleteOrder.supremum (fun v=>∃t,a≤t∧t≤b∧v=r t)
     (by obtain ⟨t,ht⟩:=h.1;exact ⟨r t,t,ht.1,ht.2,rfl⟩)
     (by obtain ⟨M,hM⟩:=h.2;exact ⟨M,by rintro v ⟨t,ha,hb,rfl⟩;exact hM t ha hb⟩))
 refine ⟨?_,?_,?_⟩
 · have hi:=hs.1 (r a) ⟨a,by grind,hab,rfl⟩
   have hn:=(hM a (by grind) hab).1;grind
 · intro t ha hb;exact hs.1 (r t) ⟨t,ha,hb,rfl⟩
 · intro c hc;exact hs.2 c (by rintro v ⟨t,ha,hb,rfl⟩;exact hc t ha hb)
noncomputable def dyadicApprox (r:K→K):Nat→K→K→K→K:=by
 classical
 exact Nat.rec (fun a b _=>cellSup r a b) (fun _ prev a b t=>if t≤(a+b)/2 then prev a ((a+b)/2) t else prev ((a+b)/2) b t)
noncomputable def dyadicCost (r:K→K):Nat→K→K→K
 | 0,a,b=>cellSup r a b*(b-a)
 | n+1,a,b=>dyadicCost r n a ((a+b)/2)+dyadicCost r n ((a+b)/2) b
theorem dyadic_cost_upper (r:K→K)(N:Nat)(a b M:K)(hab:a≤b)
 (hM:∀t:K,a≤t→t≤b→0≤r t∧r t≤M):UpperCost r a b (dyadicCost r N a b):=by
 induction N generalizing a b with
 | zero=>
   have hs:=cellSup_spec r a b hab M hM
   have h:=UpperCost.cons (r:=r) a b b (cellSup r a b) 0 hab (by grind) hs.1
     (fun t ha hb=>hs.2.1 t (by grind) (by grind)) (UpperCost.nil _)
   have he:cellSup r a b*(b-a)+0=cellSup r a b*(b-a):=by grind
   rw[he] at h;exact h
 | succ n ih=>
   let m:=(a+b)/2
   have ham:a≤m:=by unfold m;grind
   have hmb:m≤b:=by unfold m;grind
   exact upper_cost_append r a m b _ _ (ih a m ham (fun t ht0 ht1=>hM t ht0 (by grind)))
     (ih m b hmb (fun t ht0 ht1=>hM t (by grind) ht1))
theorem dyadic_approx_cell (r:K→K)(N:Nat)(a b t:K)(hat:a≤t)(htb:t≤b):
 ∃l h:K,a≤l∧l≤t∧t≤h∧h≤b∧h-l=(b-a)*SmartNetworkSequential.rad (K:=K) N∧dyadicApprox r N a b t=cellSup r l h:=by
 classical
 induction N generalizing a b with
 | zero=>
   refine ⟨a,b,by grind,hat,htb,by grind,?_,rfl⟩
   change b-a=(b-a)*1;grind
 | succ n ih=>
   let m:=(a+b)/2
   by_cases ht:t≤m
   · obtain ⟨l,h,hal,hlt,hth,hhm,hh,he⟩:=ih a m hat ht
     refine ⟨l,h,hal,hlt,hth,by unfold m at hhm;grind,?_,?_⟩
     · change h-l=(b-a)*(SmartNetworkSequential.rad (K:=K) n/2)
       unfold m at hh;grind
     · change (if t≤m then dyadicApprox r n a m t else dyadicApprox r n m b t)=cellSup r l h
       rw[if_pos ht];exact he
   · obtain ⟨l,h,hml,hlt,hth,hhb,hh,he⟩:=ih m b (by grind) htb
     refine ⟨l,h,by unfold m at hml;grind,hlt,hth,hhb,?_,?_⟩
     · change h-l=(b-a)*(SmartNetworkSequential.rad (K:=K) n/2)
       unfold m at hh;grind
     · change (if t≤m then dyadicApprox r n a m t else dyadicApprox r n m b t)=cellSup r l h
       rw[if_neg ht];exact he
theorem dyadic_approx_bounds (r:K→K)(N:Nat)(a b t M:K)(hat:a≤t)(htb:t≤b)
 (hM:∀s:K,a≤s→s≤b→0≤r s∧r s≤M):
 r t≤dyadicApprox r N a b t∧0≤dyadicApprox r N a b t∧dyadicApprox r N a b t≤M:=by
 obtain ⟨l,h,hal,hlt,hth,hhb,_,he⟩:=dyadic_approx_cell r N a b t hat htb
 have hh:=cellSup_spec r l h (by grind) M (fun s hs0 hs1=>hM s (by grind) (by grind))
 rw[he];exact ⟨hh.2.1 t hlt hth,hh.1,hh.2.2 M (fun s hs0 hs1=>(hM s (by grind) (by grind)).2)⟩
theorem dyadic_approx_USC_converges (r:K→K)(M:K)(hM:∀t:K,0≤t→t≤1→0≤r t∧r t≤M)
 (husc:∀t:K,0<t→t<1→∀c:K,r t<c→∃δ:K,0<δ∧∀s:K,0<s→s<1→ -δ<s-t→s-t<δ→r s≤c):
 ∀t:K,0<t→t<1→∀e:K,0<e→∃N:Nat,∀k,N≤k→Near (r t) (dyadicApprox r k 0 1 t) e:=by
 intro t ht0 ht1 e he
 obtain ⟨δ,hδ,hUSC⟩:=husc t ht0 ht1 (r t+e/2) (by grind)
 obtain ⟨q,hq,hqδ,hqt⟩:=minpos δ t hδ ht0
 obtain ⟨s,hs,hsq,hst⟩:=minpos q (1-t) hq (by grind)
 obtain ⟨N,hN⟩:=SmartNetworkSequential.rad_tiny s hs
 refine ⟨N,?_⟩
 intro k hk
 have hrad:=SmartNetworkSequential.rad_mono (K:=K) hk
 obtain ⟨l,h,hl0,htl,hth,hh1,hw,heq⟩:=dyadic_approx_cell r k 0 1 t (by grind) (by grind)
 have hsBound:∀v:K,l≤v→v≤h→r v≤r t+e/2:=by
   intro v hvl hvh
   have hW:h-l=SmartNetworkSequential.rad (K:=K) k:=by grind
   apply hUSC v (by grind) (by grind) (by grind) (by grind)
 have hspec:=cellSup_spec r l h (by grind) M (fun u hu1 hu2=>hM u (by grind) (by grind))
 have hUp:=hspec.2.2 (r t+e/2) hsBound
 have hLo:=hspec.2.1 t htl hth
 unfold Near
 rw[heq];grind
#print axioms SmartNetworkIntegralSymm.dyadic_approx_USC_converges
structure IntegralLaws (I:(K→K)→K→K→K)(Valid:(K→K)→Prop):Prop where
 const_valid:∀c:K,Valid (fun _=>c)
 piecewise_valid:∀(f g:K→K)(m:K),(Valid f)→(Valid g)→Valid (fun t=>@ite K (t≤m) (Classical.propDecidable _) (f t) (g t))
 mono:∀(f g:K→K),Valid f→Valid g→∀a b:K,a≤b→(∀t:K,a<t→t<b→f t≤g t)→I f a b≤I g a b
 constant:∀c a b:K,a≤b→I (fun _=>c) a b=c*(b-a)
 add:∀f:K→K,Valid f→∀a m b:K,a≤m→m≤b→I f a b=I f a m+I f m b
 dominated:∀(f:Nat→K→K)(g:K→K)(M:K),Valid g→(∀k,Valid (f k))→
   (∀k t,0<t→t<1→0≤f k t∧f k t≤M)→(∀t,0<t→t<1→0≤g t∧g t≤M)→
   (∀t,0<t→t<1→∀e:K,0<e→∃N:Nat,∀k,N≤k→Near (g t) (f k t) e)→
   ∀e:K,0<e→∃N:Nat,∀k,N≤k→Near (I g 0 1) (I (f k) 0 1) e
omit [CompleteOrder K] in
theorem integral_congr_open (I:(K→K)→K→K→K)(Valid:(K→K)→Prop)(laws:IntegralLaws I Valid)
 (f g:K→K)(hf:Valid f)(hg:Valid g)(a b:K)(hab:a≤b)
 (he:∀t:K,a<t→t<b→f t=g t):I f a b=I g a b:=by
 have h1:=laws.mono f g hf hg a b hab (fun t ht0 ht1=>by rw[he t ht0 ht1];grind)
 have h2:=laws.mono g f hg hf a b hab (fun t ht0 ht1=>by rw[he t ht0 ht1];grind)
 grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dyadic_approx_valid (I:(K→K)→K→K→K)(Valid:(K→K)→Prop)(laws:IntegralLaws I Valid)
 (r:K→K)(N:Nat)(a b:K):Valid (dyadicApprox r N a b):=by
 classical
 induction N generalizing a b with
 | zero=>exact laws.const_valid _
 | succ n ih=>
   let m:=(a+b)/2
   exact laws.piecewise_valid (dyadicApprox r n a m) (dyadicApprox r n m b) m (ih a m) (ih m b)
theorem dyadic_cost_integral (I:(K→K)→K→K→K)(Valid:(K→K)→Prop)(laws:IntegralLaws I Valid)
 (r:K→K)(N:Nat)(a b:K)(hab:a≤b):
 I (dyadicApprox r N a b) a b=dyadicCost r N a b:=by
 classical
 induction N generalizing a b with
 | zero=>exact laws.constant _ _ _ hab
 | succ n ih=>
   let m:=(a+b)/2
   have ham:a≤m:=by unfold m;grind
   have hmb:m≤b:=by unfold m;grind
   let f:=dyadicApprox r (n+1) a b
   let fl:=dyadicApprox r n a m
   let fr:=dyadicApprox r n m b
   have hf:Valid f:=dyadic_approx_valid I Valid laws r (n+1) a b
   have hfl:Valid fl:=dyadic_approx_valid I Valid laws r n a m
   have hfr:Valid fr:=dyadic_approx_valid I Valid laws r n m b
   have hleft:I f a m=I fl a m:=by
     apply integral_congr_open I Valid laws f fl hf hfl a m ham
     intro t _ ht
     change (if t≤m then fl t else fr t)=fl t
     rw[if_pos (by grind)]
   have hright:I f m b=I fr m b:=by
     apply integral_congr_open I Valid laws f fr hf hfr m b hmb
     intro t ht _
     change (if t≤m then fl t else fr t)=fr t
     rw[if_neg (by grind)]
   change I f a b=dyadicCost r n a m+dyadicCost r n m b
   rw[laws.add f hf a m b ham hmb,hleft,hright]
   rw[ih a m ham,ih m b hmb]
omit [CompleteOrder K] in
theorem upper_cost_integral_bound (I:(K→K)→K→K→K)(Valid:(K→K)→Prop)(laws:IntegralLaws I Valid)
 (r:K→K)(hr:Valid r)(a b C:K)(h:UpperCost r a b C):I r a b≤C:=by
 induction h with
 | nil a=>
   have he:I r a a=I (fun _=>0) a a:=integral_congr_open I Valid laws r (fun _=>0) hr (laws.const_valid 0) a a (by grind) (by intro t h1 h2;grind)
   rw[he,laws.constant 0 a a (by grind)];grind
 | cons a t b c C hat htb hc hbound hrest ih=>
   have hleft:=laws.mono r (fun _=>c) hr (laws.const_valid c) a t hat hbound
   rw[laws.constant c a t hat] at hleft
   rw[laws.add r hr a t b hat htb];grind
theorem upper_integral_is_integral (I:(K→K)→K→K→K)(Valid:(K→K)→Prop)(laws:IntegralLaws I Valid)
 (r:K→K)(hr:Valid r)(M:K)(hM:∀t:K,0≤t→t≤1→0≤r t∧r t≤M)
 (husc:∀t:K,0<t→t<1→∀c:K,r t<c→∃δ:K,0<δ∧∀s:K,0<s→s<1→ -δ<s-t→s-t<δ→r s≤c):
 upperIntegral r=I r 0 1:=by
 have hM0:0≤M:=by have:=hM 0 (by grind) (by grind);grind
 have hne:∃C,UpperCost r 0 1 C:=⟨M,constant_upper_cost r M hM0 (fun t ht0 ht1=>(hM t (by grind) (by grind)).2)⟩
 have hispec:=upper_integral_spec r hne
 have hLo:I r 0 1≤upperIntegral r:=hispec.2.2 _ (fun C hC=>upper_cost_integral_bound I Valid laws r hr 0 1 C hC)
 have hUp:∀k,upperIntegral r≤I (dyadicApprox r k 0 1) 0 1:=by
   intro k
   rw[dyadic_cost_integral I Valid laws r k 0 1 (by grind)]
   exact hispec.2.1 _ (dyadic_cost_upper r k 0 1 M (by grind) hM)
 have hconv:=laws.dominated (fun k=>dyadicApprox r k 0 1) r M hr
   (fun k=>dyadic_approx_valid I Valid laws r k 0 1)
   (fun k t ht0 ht1=>(dyadic_approx_bounds r k 0 1 t M (by grind) (by grind) hM).2)
   (fun t ht0 ht1=>hM t (by grind) (by grind))
   (dyadic_approx_USC_converges r M hM husc)
 by_cases h:upperIntegral r≤I r 0 1
 · grind
 · let e:=upperIntegral r-I r 0 1
   have he:0<e:=by unfold e;grind
   obtain ⟨N,hN⟩:=hconv e he
   have hN':=hN N (by omega)
   unfold Near e at hN'
   have hu:=hUp N;grind
#print axioms SmartNetworkIntegralSymm.upper_integral_is_integral
omit [CompleteOrder K] in
theorem upper_cost_interior_congr (r s:K→K)(a b C:K)(h:UpperCost r a b C)
 (he:∀t,a<t→t<b→r t=s t):UpperCost s a b C:=by
 induction h with
 | nil=>exact UpperCost.nil _
 | cons a t b c C hat htb hc hbound hrest ih=>
   apply UpperCost.cons a t b c C hat htb hc
   · intro v hv0 hv1;rw[←he v hv0 (by grind)];exact hbound v hv0 hv1
   · apply ih;intro v hv0 hv1;exact he v (by grind) hv1
theorem upper_integral_interior_congr (r s:K→K)(hne:∃C,UpperCost r 0 1 C)(he:∀t:K,0<t→t<1→r t=s t):
 upperIntegral r=upperIntegral s:=by
 have heq:∀C,UpperCost r 0 1 C↔UpperCost s 0 1 C:=fun C=>⟨fun h=>upper_cost_interior_congr r s 0 1 C h he,fun h=>upper_cost_interior_congr s r 0 1 C h (fun t ht0 ht1=>(he t ht0 ht1).symm)⟩
 obtain ⟨C,hC⟩:=hne
 have hr:=upper_integral_spec r ⟨C,hC⟩
 have hs:=upper_integral_spec s ⟨C,(heq C).mp hC⟩
 have h1:=hr.2.2 (upperIntegral s) (fun C hC=>hs.2.1 C ((heq C).mp hC))
 have h2:=hs.2.2 (upperIntegral r) (fun C hC=>hr.2.1 C ((heq C).mpr hC))
 grind
noncomputable def arcProfile {n:Nat}(rho:Vec (K:=K) n→K)(L:K)(x y:Vec (K:=K) n)(t:K):K:=by
 classical
 exact if 0<t∧t<1 then rho (linePath x y t) else L
omit [CompleteOrder K] in
theorem arc_profile_bounds {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hRho:∀x,U x→0≤rho x∧rho x≤L)(x y:Vec (K:=K) n)(hxy:Legal U (x,y)):
 ∀t:K,0≤t→t≤1→0≤arcProfile rho L x y t∧arcProfile rho L x y t≤L:=by
 classical
 intro t _ _
 unfold arcProfile
 split
 · rename_i h;exact hRho _ (hxy.2.2 t h.1 h.2)
 · exact ⟨hL,by grind⟩
theorem arc_profile_USC {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(L:K)
 (husc:UpperSC U rho)(x y:Vec (K:=K) n)(hxy:Legal U (x,y)):
 ∀t:K,0<t→t<1→∀c:K,arcProfile rho L x y t<c→∃δ:K,0<δ∧∀s:K,0<s→s<1→
 -δ<s-t→s-t<δ→arcProfile rho L x y s≤c:=by
 classical
 intro t ht0 ht1 c hc
 unfold arcProfile at hc
 rw[if_pos ⟨ht0,ht1⟩] at hc
 obtain ⟨r,hr,hR⟩:=husc _ (hxy.2.2 t ht0 ht1) c hc
 let D:=distance x y
 have hD:0≤D:=(distance_spec x y).1
 let δ:=r/(D+1)
 have hδ:0<δ:=positive_div _ _ hr (by grind)
 refine ⟨δ,hδ,?_⟩
 intro s hs0 hs1 hslo hshi
 unfold arcProfile;rw[if_pos ⟨hs0,hs1⟩]
 apply hR _ (hxy.2.2 s hs0 hs1)
 rw[SmartNetworkRigidReverse.line_dist,←(distance_spec x y).2]
 change (s-t)*(s-t)*(D*D)<r*r
 have hδeq:δ*(D+1)=r:=by unfold δ;grind
 have hhi:=OrderedRing.mul_lt_mul_of_pos_right hshi (by grind:0<D+1)
 have hlo:=OrderedRing.mul_lt_mul_of_pos_right hslo (by grind:0<D+1)
 have hh1:-(r)<(s-t)*D:=by
   by_cases h:s-t≤0
   · grind
   · have hp:=OrderedRing.mul_nonneg (by grind:0≤s-t) hD;grind
 have hh2:(s-t)*D<r:=by
   by_cases h:0≤s-t
   · grind
   · have hp:=OrderedRing.mul_nonneg (by grind:0≤ -(s-t)) hD;grind
 have hp:=OrderedRing.mul_pos (by grind:0<r-(s-t)*D) (by grind:0<r+(s-t)*D)
 grind
theorem arc_upper_is_integral (I:(K→K)→K→K→K)(Valid:(K→K)→Prop)(laws:IntegralLaws I Valid)
 {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hRho:∀x,U x→0≤rho x∧rho x≤L)(husc:UpperSC U rho)(x y:Vec (K:=K) n)(hxy:Legal U (x,y))
 (hvalid:Valid (arcProfile rho L x y)):
 arcUpperIntegral rho x y=I (arcProfile rho L x y) 0 1*distance x y:=by
 let r:=fun t=>rho (linePath x y t)
 have hne:∃C,UpperCost r 0 1 C:=⟨L,constant_upper_cost r L hL (fun t ht0 ht1=>(hRho _ (hxy.2.2 t ht0 ht1)).2)⟩
 have he:∀t:K,0<t→t<1→r t=arcProfile rho L x y t:=by
   classical
   intro t ht0 ht1;unfold arcProfile;rw[if_pos ⟨ht0,ht1⟩]
 have hh:=upper_integral_interior_congr r (arcProfile rho L x y) hne he
 have hI:=upper_integral_is_integral I Valid laws (arcProfile rho L x y) hvalid L
   (arc_profile_bounds U rho L hL hRho x y hxy) (arc_profile_USC U rho L husc x y hxy)
 unfold arcUpperIntegral
 change upperIntegral r*distance x y=_
 rw[hh,hI]
#print axioms SmartNetworkIntegralSymm.arc_upper_is_integral
end Field
end SmartNetworkIntegralSymm
