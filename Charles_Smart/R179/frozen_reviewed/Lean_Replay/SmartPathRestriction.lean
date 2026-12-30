import SmartPathCriterion
namespace SmartPathRestriction
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential SmartNetworkContinuousGlue SmartNetworkIntegralSymm SmartPathCriterion
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] in
theorem interval_constant_upper_cost (r:K→K)(a b c:K)(hab:a≤b)(hc:0≤c)(h:∀t:K,a<t→t<b→r t≤c):
 UpperCost r a b (c*(b-a)):=by
 have hh:=UpperCost.cons (r:=r) a b b c 0 hab (by grind) hc h (UpperCost.nil _)
 have he:c*(b-a)+0=c*(b-a):=by grind
 rw[he] at hh;exact hh
theorem interval_integral_inf (r:K→K)(a b:K)(hne:∃C,UpperCost r a b C):
 ∃I:K,0≤I∧(∀C,UpperCost r a b C→I≤C)∧∀l:K,(∀C,UpperCost r a b C→l≤C)→l≤I:=by
 let neg:=fun v:K=>∃C,UpperCost r a b C∧v= -C
 obtain ⟨C,hC⟩:=hne
 have hne':neg (-C):=⟨C,hC,rfl⟩
 have hupper:∀v,neg v→v≤0:=by rintro v ⟨C,hC,rfl⟩;have:=upper_cost_nonneg r a b C hC;grind
 obtain ⟨M,hM,hmin⟩:=CompleteOrder.supremum neg ⟨_,hne'⟩ ⟨0,hupper⟩
 refine ⟨-M,?_,?_,?_⟩
 · have h:=hmin 0 hupper;grind
 · intro C hC;have h:=hM (-C) ⟨C,hC,rfl⟩;grind
 · intro l hl
   have h:=hmin (-l) (by rintro v ⟨C,hC,rfl⟩;have:=hl C hC;grind)
   grind
noncomputable def intervalIntegral (r:K→K)(a b:K):K:=by
 classical
 exact if h:∃C,UpperCost r a b C then Classical.choose (interval_integral_inf r a b h) else 0
theorem interval_integral_spec (r:K→K)(a b:K)(hne:∃C,UpperCost r a b C):
 0≤intervalIntegral r a b∧(∀C,UpperCost r a b C→intervalIntegral r a b≤C)∧∀l:K,(∀C,UpperCost r a b C→l≤C)→l≤intervalIntegral r a b:=by
 classical
 unfold intervalIntegral;rw[dif_pos hne]
 exact Classical.choose_spec (interval_integral_inf r a b hne)
theorem interval_integral_eq_upper (r:K→K)(hne:∃C,UpperCost r 0 1 C):intervalIntegral r 0 1=upperIntegral r:=by
 have h:=interval_integral_spec r 0 1 hne
 have hh:=upper_integral_spec r hne
 have h1:=h.2.2 _ hh.2.1
 have h2:=hh.2.2 _ h.2.1
 grind
theorem interval_integral_approx (r:K→K)(a b:K)(hne:∃C,UpperCost r a b C)(e:K)(he:0<e):
 ∃C,UpperCost r a b C∧C<intervalIntegral r a b+e:=by
 classical
 by_cases h:∃C,UpperCost r a b C∧C<intervalIntegral r a b+e
 · exact h
 · exfalso
   have hs:=interval_integral_spec r a b hne
   have hu:=hs.2.2 (intervalIntegral r a b+e) (fun C hC=>by
     by_cases h':intervalIntegral r a b+e≤C
     · exact h'
     · exact False.elim (h ⟨C,hC,by grind⟩))
   grind
theorem interval_integral_add (r:K→K)(a t b M:K)(hat:a≤t)(htb:t≤b)(hM:0≤M)
 (hR:∀s,a<s→s<b→r s≤M):
 intervalIntegral r a b=intervalIntegral r a t+intervalIntegral r t b:=by
 have hab:a≤b:=by grind
 have hne:∃C,UpperCost r a b C:=⟨_,interval_constant_upper_cost r a b M hab hM hR⟩
 have hn1:∃C,UpperCost r a t C:=⟨_,interval_constant_upper_cost r a t M hat hM (fun s hs0 hs1=>hR s hs0 (by grind))⟩
 have hn2:∃C,UpperCost r t b C:=⟨_,interval_constant_upper_cost r t b M htb hM (fun s hs0 hs1=>hR s (by grind) hs1)⟩
 have hs:=interval_integral_spec r a b hne
 have h1:=interval_integral_spec r a t hn1
 have h2:=interval_integral_spec r t b hn2
 have hlo:intervalIntegral r a t+intervalIntegral r t b≤intervalIntegral r a b:=by
   apply hs.2.2
   intro C hC
   obtain ⟨C1,C2,hC1,hC2,hEq⟩:=upper_cost_refine r a b C hC t hat htb
   have ha:=h1.2.1 _ hC1
   have hb:=h2.2.1 _ hC2
   grind
 by_cases h:intervalIntegral r a b≤intervalIntegral r a t+intervalIntegral r t b
 · grind
 · let e:=(intervalIntegral r a b-intervalIntegral r a t-intervalIntegral r t b)/3
   have he:0<e:=positive_div _ _ (by grind) (by grind)
   obtain ⟨C1,hC1,hC1'⟩:=interval_integral_approx r a t hn1 e he
   obtain ⟨C2,hC2,hC2'⟩:=interval_integral_approx r t b hn2 e he
   have hc:=hs.2.1 _ (upper_cost_append r a t b C1 C2 hC1 hC2)
   unfold e at hC1' hC2';grind
omit [CompleteOrder K] in
theorem upper_cost_affine (r:K→K)(a d:K)(hd:0<d)(s t C:K)
 (h:UpperCost (fun x=>r (a+d*x)) s t C):
 UpperCost r (a+d*s) (a+d*t) (d*C):=by
 induction h with
 | nil s=>
   have he:d*0=0:=by grind
   rw[he];exact UpperCost.nil _
 | cons s u t c C hsu hut hc hB hRest ih=>
   have hsu':a+d*s≤a+d*u:=by have:=OrderedRing.mul_le_mul_of_nonneg_left hsu (by grind:0≤d);grind
   have hut':a+d*u≤a+d*t:=by have:=OrderedRing.mul_le_mul_of_nonneg_left hut (by grind:0≤d);grind
   have hB':∀v:K,a+d*s<v→v<a+d*u→r v≤c:=by
     intro v hv1 hv2
     let x:=(v-a)/d
     have he:a+d*x=v:=by unfold x;grind
     have hx1:s<x:=by
       by_cases h:s<x
       · exact h
       · have hm:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:x≤s) (by grind:0≤d)
         grind
     have hx2:x<u:=by
       by_cases h:x<u
       · exact h
       · have hm:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:u≤x) (by grind:0≤d)
         grind
     have h:=hB x hx1 hx2;rw[he] at h;exact h
   have h:=UpperCost.cons (a+d*s) (a+d*u) (a+d*t) c (d*C) hsu' hut' hc hB' ih
   have he:c*(a+d*u-(a+d*s))+d*C=d*(c*(u-s)+C):=by grind
   rw[he] at h;exact h
omit [CompleteOrder K] in
theorem upper_cost_affine_reverse (r:K→K)(a d:K)(hd:0<d)(s t C:K)
 (h:UpperCost r (a+d*s) (a+d*t) C):
 UpperCost (fun x=>r (a+d*x)) s t (C/d):=by
 let r':=fun x=>r (a+d*x)
 have hdd:0<1/d:=positive_div _ _ (by grind) hd
 let a':= -a/d
 let d':=1/d
 have hfun:(fun x=>r' (a'+d'*x))=r:=by funext x;unfold r' a' d';congr 1;grind
 have h':UpperCost (fun x=>r' (a'+d'*x)) (a+d*s) (a+d*t) C:=by rw[hfun];exact h
 have hh:=upper_cost_affine r' a' d' hdd (a+d*s) (a+d*t) C h'
 have he1:a'+d'*(a+d*s)=s:=by unfold a' d';grind
 have he2:a'+d'*(a+d*t)=t:=by unfold a' d';grind
 have he3:d'*C=C/d:=by unfold d';grind
 rw[he1,he2,he3] at hh;exact hh
theorem interval_integral_affine (r:K→K)(a b M:K)(hab:a<b)(hM:0≤M)(hR:∀t,a<t→t<b→r t≤M):
 intervalIntegral r a b=(b-a)*upperIntegral (fun t=>r (a+(b-a)*t)):=by
 let d:=b-a
 have hd:0<d:=by unfold d;grind
 let r':=fun t=>r (a+d*t)
 have hne:∃C,UpperCost r a b C:=⟨_,interval_constant_upper_cost r a b M (by grind) hM hR⟩
 have hne':∃C,UpperCost r' 0 1 C:=⟨M,constant_upper_cost r' M hM (by
   intro t ht0 ht1;unfold r'
   apply hR
   · have:=OrderedRing.mul_pos hd ht0;grind
   · have h:=OrderedRing.mul_lt_mul_of_pos_left ht1 hd;unfold d at h;grind)⟩
 have hs:=interval_integral_spec r a b hne
 have hs':=upper_integral_spec r' hne'
 have hleft:intervalIntegral r a b/d≤upperIntegral r':=by
   apply hs'.2.2
   intro C hC
   have hh:=upper_cost_affine r a d hd 0 1 C hC
   have h0:a+d*0=a:=by grind
   have h1:a+d*1=b:=by unfold d;grind
   rw[h0,h1] at hh
   have h:=hs.2.1 _ hh
   by_cases he:intervalIntegral r a b/d≤C
   · exact he
   · have hm:=OrderedRing.mul_lt_mul_of_pos_right (by grind:C<intervalIntegral r a b/d) hd
     have heq:intervalIntegral r a b/d*d=intervalIntegral r a b:=by grind
     rw[heq] at hm;grind
 have hright:d*upperIntegral r'≤intervalIntegral r a b:=by
   apply hs.2.2
   intro C hC
   have h0:a+d*0=a:=by grind
   have h1:a+d*1=b:=by unfold d;grind
   have hc:UpperCost r (a+d*0) (a+d*1) C:=by rw[h0,h1];exact hC
   have hh:=upper_cost_affine_reverse r a d hd 0 1 C hc
   have h:=hs'.2.1 _ hh
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right h (by grind:0≤d)
   have heq:C/d*d=C:=by grind
   rw[heq] at hm;grind
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hleft (by grind:0≤d)
 have heq:intervalIntegral r a b/d*d=intervalIntegral r a b:=by grind
 rw[heq] at hm
 grind
#print axioms SmartPathRestriction.interval_integral_affine
theorem curve_interval_integral_bound {n d:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)
 (f:Vec (K:=K) n→Vec (K:=K) d)(L M D:K)(hL:0≤L)(hM:0≤M)(hD:0<D)(hG:GlobalLip (Closure U) f L)
 (gamma:K→Vec (K:=K) n)(hlegal:CurveLegal U gamma)(hgamma:CurveLip gamma D)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))(hBound:∀u,U u→Lf u≤rho u)
 (hRho:∀u,U u→rho u≤M)(a b:K)(ha:0≤a)(hab:a≤b)(hb:b≤1):
 distance (f (gamma a)) (f (gamma b))≤intervalIntegral (fun t=>rho (gamma t)) a b*D:=by
 let r:=fun t=>rho (gamma t)
 have hne:∃C,UpperCost r a b C:=⟨_,interval_constant_upper_cost r a b M hab hM (fun t ht0 ht1=>hRho _ (hlegal.2.2 t (by grind) (by grind)))⟩
 have hi:=interval_integral_spec r a b hne
 let S:=distance (f (gamma a)) (f (gamma b))
 have hl:∀C,UpperCost r a b C→S/D≤C:=by
   intro C hC
   have hh:=curve_cost_dominates U rho f L D hL (by grind) hG gamma hlegal hgamma Lf hExact hBound a b C hC ha hb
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
omit [CompleteOrder K] in
theorem scalar_saturation (d0 d1 d2 d3 e0 I0 I1 I2 D:K)
 (h0:(I0+(I1+I2))*D≤d0)(h1:d1≤I0*D)(h2:d2≤I1*D)(h3:d3≤I2*D)
 (ht1:d0≤d1+e0)(ht2:e0≤d2+d3):d2=I1*D:=by grind

theorem saturated_path_subinterval {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L D:K)(hL:0≤L)(hD:0<D)(hG:GlobalLip (Closure U) f L)
 (gamma:K→Vec (K:=K) n)(hlegal:CurveLegal U gamma)(hgamma:CurveLip gamma D)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))
 (hSat:upperIntegral (fun t=>Lf (gamma t))*D≤distance (f (gamma 0)) (f (gamma 1)))
 (a b:K)(ha:0≤a)(hab:a≤b)(hb:b≤1):
 distance (f (gamma a)) (f (gamma b))=intervalIntegral (fun t=>Lf (gamma t)) a b*D:=by
 let r:=fun t=>Lf (gamma t)
 have hRho:=exact_lip_global_bound U f Lf L hL hG hExact
 have hR:∀t:K,0<t→t<1→r t≤L:=fun t ht0 ht1=>(hRho _ (hlegal.2.2 t ht0 ht1)).2
 have hne:∃C,UpperCost r 0 1 C:=⟨L,constant_upper_cost r L hL hR⟩
 have I1:=interval_integral_add r 0 a 1 L ha (by grind) hL hR
 have I2:=interval_integral_add r a b 1 L hab hb hL (fun t ht0 ht1=>hR t (by grind) ht1)
 rw[interval_integral_eq_upper r hne,I2] at I1
 have hdist:=fun (a b:K)(ha:0≤a)(hab:a≤b)(hb:b≤1)=>curve_interval_integral_bound U Lf f L L D hL hL hD hG gamma hlegal hgamma Lf hExact (fun _ _=>by grind) (fun u hu=>(hRho u hu).2) a b ha hab hb
 have h1:=hdist 0 a (by grind) ha (by grind)
 have h2:=hdist a b ha hab hb
 have h3:=hdist b 1 (by grind) hb (by grind)
 have ht1:=distance_triangle (f (gamma 0)) (f (gamma a)) (f (gamma 1))
 have ht2:=distance_triangle (f (gamma a)) (f (gamma b)) (f (gamma 1))
 change distance (f (gamma a)) (f (gamma b))=intervalIntegral r a b*D
 change upperIntegral r*D≤distance (f (gamma 0)) (f (gamma 1)) at hSat
 rw[I1] at hSat
 exact scalar_saturation _ _ _ _ _ _ _ _ D hSat h1 h2 h3 ht1 ht2
theorem curve_affine_lip {n:Nat}(gamma:K→Vec (K:=K) n)(D:K)(_hD:0≤D)(hgamma:CurveLip gamma D)
 (a b:K)(ha:0≤a)(hab:a≤b)(hb:b≤1):
 CurveLip (fun t=>gamma (a+(b-a)*t)) ((b-a)*D):=by
 intro s t hs hst ht
 have hba:0≤b-a:=by grind
 have hs0:0≤a+(b-a)*s:=by have:=OrderedRing.mul_nonneg hba hs;grind
 have hst':a+(b-a)*s≤a+(b-a)*t:=by have:=OrderedRing.mul_le_mul_of_nonneg_left hst hba;grind
 have ht1:a+(b-a)*t≤1:=by have:=OrderedRing.mul_le_mul_of_nonneg_left ht hba;grind
 have h:=hgamma _ _ hs0 hst' ht1
 grind
theorem saturated_path_affine_subinterval {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L D:K)(hL:0≤L)(hD:0<D)(hG:GlobalLip (Closure U) f L)
 (gamma:K→Vec (K:=K) n)(hlegal:CurveLegal U gamma)(hgamma:CurveLip gamma D)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))
 (hSat:upperIntegral (fun t=>Lf (gamma t))*D≤distance (f (gamma 0)) (f (gamma 1)))
 (a b:K)(ha:0≤a)(hab:a<b)(hb:b≤1):
 upperIntegral (fun t=>Lf (gamma (a+(b-a)*t)))*((b-a)*D)=distance (f (gamma a)) (f (gamma b)):=by
 have h:=saturated_path_subinterval U f L D hL hD hG gamma hlegal hgamma Lf hExact hSat a b ha (by grind) hb
 have hRho:=exact_lip_global_bound U f Lf L hL hG hExact
 have hI:=interval_integral_affine (fun t=>Lf (gamma t)) a b L hab hL
   (fun t ht0 ht1=>(hRho _ (hlegal.2.2 t (by grind) (by grind))).2)
 rw[hI] at h;grind
#print axioms SmartPathRestriction.saturated_path_affine_subinterval
theorem curve_forward_exit {n:Nat}(V:Vec (K:=K) n→Prop)(hOpen:OpenSet V)(gamma:K→Vec (K:=K) n)
 (D:K)(hD:0≤D)(hgamma:CurveLip gamma D)(a:K)(ha0:0≤a)(ha1:a<1)(ha:V (gamma a))(hout:¬V (gamma 1)):
 ∃b:K,a<b∧b≤1∧Boundary V (gamma b)∧∀t,a≤t→t<b→V (gamma t):=by
 let P:=fun t:K=>a≤t∧t≤1∧∀s,a≤s→s≤t→V (gamma s)
 have h0:P a:=by
   refine ⟨by grind,by grind,?_⟩
   intro s hs ht
   have he:s=a:=by grind
   rw[he];exact ha
 obtain ⟨b,hb,hbmin⟩:=CompleteOrder.supremum P ⟨a,h0⟩ ⟨1,fun t ht=>ht.2.1⟩
 have hb0:a≤b:=hb a h0
 have hb1:b≤1:=hbmin 1 (fun t ht=>ht.2.1)
 have below:∀e:K,0<e→∃s,P s∧b-e<s:=by
   intro e he
   by_cases h:∃s,P s∧b-e<s
   · exact h
   · have hlow:∀s,P s→s≤b-e:=by
       intro s hs
       by_cases h':s≤b-e
       · exact h'
       · exact False.elim (h ⟨s,hs,by grind⟩)
     have hh:=hbmin _ hlow
     grind
 have hpath:∀t,a≤t→t<b→V (gamma t):=by
   intro t ht htb
   obtain ⟨s,hs,hst⟩:=below (b-t) (by grind)
   exact hs.2.2 t ht (by grind)
 have hbpos:a<b:=by
   obtain ⟨r,hr,hball⟩:=hOpen _ ha
   let e:=r/(D+1)
   have he:0<e:=positive_div _ _ hr (by grind)
   obtain ⟨t,ht,ht1,ht2⟩:=minpos (1-a) e (by grind) he
   have htP:P (a+t):=by
     refine ⟨by grind,by grind,?_⟩
     intro s hs hst
     have hNear:=curve_near_parameter gamma D hD hgamma r hr s a (by grind) (by grind) ha0 (by grind) (by unfold e at ht2;grind) (by unfold e at ht2;grind)
     exact hball _ hNear
   have hh:=hb _ htP
   grind
 have hbnot:¬V (gamma b):=by
   intro hV
   by_cases he:b=1
   · rw[he] at hV;exact hout hV
   · obtain ⟨r,hr,hball⟩:=hOpen _ hV
     let e:=r/(D+1)
     have he':0<e:=positive_div _ _ hr (by grind)
     obtain ⟨d,hd,hd1,hd2⟩:=minpos (1-b) e (by grind) he'
     have hp:P (b+d):=by
       refine ⟨by grind,by grind,?_⟩
       intro s hs hst
       by_cases h:s<b
       · exact hpath s hs h
       · exact hball _ (curve_near_parameter gamma D hD hgamma r hr s b (by grind) (by grind) (by grind) hb1 (by unfold e at hd2;grind) (by unfold e at hd2;grind))
     have hcontr:=hb (b+d) hp
     grind
 have hbcl:Closure V (gamma b):=by
   intro r hr
   let e:=r/(D+1)
   have he:0<e:=positive_div _ _ hr (by grind)
   obtain ⟨d,hd,hd1,hd2⟩:=minpos (b-a) e (by grind) he
   let s:=b-d
   have hsn:a≤s:=by unfold s;grind
   have hsb:s<b:=by unfold s;grind
   exact ⟨gamma s,hpath s hsn hsb,curve_near_parameter gamma D hD hgamma r hr s b (by grind) (by grind) (by grind) hb1 (by unfold e at hd2;unfold s;grind) (by unfold e at hd2;unfold s;grind)⟩
 exact ⟨b,hbpos,hb1,⟨hbcl,hbnot⟩,hpath⟩
theorem reverse_curve_lip {n:Nat}(gamma:K→Vec (K:=K) n)(D:K)(hgamma:CurveLip gamma D):
 CurveLip (fun t=>gamma (1-t)) D:=by
 intro s t hs hst ht
 rw[distance_symm]
 have hh:=hgamma (1-t) (1-s) (by grind) (by grind) (by grind)
 grind
theorem curve_both_exits {n:Nat}(V:Vec (K:=K) n→Prop)(hOpen:OpenSet V)(gamma:K→Vec (K:=K) n)
 (D:K)(hD:0≤D)(hgamma:CurveLip gamma D)(t0:K)(ht0:0<t0)(ht1:t0<1)(hx:V (gamma t0))
 (h0:¬V (gamma 0))(h1:¬V (gamma 1)):
 ∃a b:K,0≤a∧a<t0∧t0<b∧b≤1∧Boundary V (gamma a)∧Boundary V (gamma b)∧
 (∀t,a<t→t<b→V (gamma t)):=by
 obtain ⟨b,hb0,hb1,hbb,hB⟩:=curve_forward_exit V hOpen gamma D hD hgamma t0 (by grind) ht1 hx h1
 let gr:=fun t=>gamma (1-t)
 have hgr:CurveLip gr D:=reverse_curve_lip gamma D hgamma
 have he:1-(1-t0)=t0:=by grind
 have hx':V (gr (1-t0)):=by unfold gr;rw[he];exact hx
 have hout:¬V (gr 1):=by
   unfold gr
   have h:(1:K)-1=0:=by grind
   rw[h];exact h0
 obtain ⟨r,hr0,hr1,hrb,hR⟩:=curve_forward_exit V hOpen gr D hD hgr (1-t0) (by grind) (by grind) hx' hout
 let a:=1-r
 refine ⟨a,b,by unfold a;grind,by unfold a;grind,hb0,hb1,hrb,hbb,?_⟩
 intro t hta htb
 by_cases h:t0≤t
 · exact hB t h htb
 · have h':V (gr (1-t)):=hR (1-t) (by grind) (by unfold a at hta;grind)
   unfold gr at h';have he':1-(1-t)=t:=by grind
   rw[he'] at h';exact h'
#print axioms SmartPathRestriction.curve_both_exits
end Field
end SmartPathRestriction
