import SmartNetworkAugment
namespace SmartNetworkIntegral
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
omit [CompleteOrder K] in
theorem line_closed {n:Nat}(U:Vec (K:=K) n→Prop)(x y:Vec (K:=K) n)(hx:Closure U x)(hy:Closure U y)
 (hs:SegmentInterior U x y)(t:K)(ht0:0≤t)(ht1:t≤1):Closure U (linePath x y t):=by
 by_cases h:t=0
 · rw[h,SmartNetworkRigidReverse.line_zero];exact hx
 · by_cases h':t=1
   · rw[h',SmartNetworkRigidReverse.line_one];exact hy
   · exact closure_inside _ _ (hs t (by grind) (by grind))
theorem global_distance_bound {n d:Nat}(X:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L:K)(hL:0≤L)(hG:GlobalLip X f L)(x y:Vec (K:=K) n)(hx:X x)(hy:X y):
 distance (f x) (f y)≤L*distance x y:=by
 have h:=hG x y hx hy
 have hp:=distance_spec x y
 apply (distance_le_iff _ _ _ (OrderedRing.mul_nonneg hL hp.1)).mpr
 rw[←hp.2] at h;grind
theorem distance_from_start_step {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L:K)(hL:0≤L)(hG:GlobalLip (Closure U) f L)(x y:Vec (K:=K) n)(hxy:Legal U (x,y))
 (a s t:K)(hs0:0≤s)(hst:s≤t)(ht1:t≤1):
 distance (f (linePath x y a)) (f (linePath x y t))-distance (f (linePath x y a)) (f (linePath x y s))≤
 L*distance x y*(t-s):=by
 have htri:=distance_triangle (f (linePath x y a)) (f (linePath x y s)) (f (linePath x y t))
 have hh:=global_distance_bound (Closure U) f L hL hG _ _
   (line_closed U x y hxy.1 hxy.2.1 hxy.2.2 s hs0 (by grind))
   (line_closed U x y hxy.1 hxy.2.1 hxy.2.2 t (by grind) ht1)
 rw[distance_line x y s t hst] at hh
 grind
theorem local_interval_bound {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L:K)(hL:0≤L)(hG:GlobalLip (Closure U) f L)(x y:Vec (K:=K) n)(hxy:Legal U (x,y))
 (a b c:K)(ha:0≤a)(hab:a≤b)(hb:b≤1)(hc:0≤c)
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))
 (hBound:∀t,a<t→t<b→Lf (linePath x y t)≤c):
 distance (f (linePath x y a)) (f (linePath x y b))≤c*(b-a)*distance x y:=by
 let D:=distance x y
 have hD:0≤D:=(distance_spec x y).1
 let g:=fun t=>distance (f (linePath x y a)) (f (linePath x y t))
 have hga:g a=0:=distance_self _
 have hgB:∀s t,a≤s→s≤t→t≤b→g t-g s≤(L*D)*(t-s):=fun s t hs hst ht=>distance_from_start_step U f L hL hG x y hxy a s t (by grind) hst (by grind)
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
     have htu:=hxy.2.2 t ht0 ht1
     have htl:=hBound t (by grind) ht'
     obtain ⟨r,hr,hlocal⟩:=(hExact _ htu).2.1 c' (by unfold c';grind)
     let r0:=r/(D+1)
     have hr0:0<r0:=positive_div _ _ hr (by grind)
     obtain ⟨r',hr',hr'a,hr'b⟩:=minpos r0 (b-t) hr0 (by grind)
     refine ⟨r',hr',?_⟩
     intro s hts hsb hsr
     have hs0:0<s:=by grind
     have hs1:s<1:=by grind
     have hsu:=hxy.2.2 s hs0 hs1
     have hrt:distSq (linePath x y t) (linePath x y t)<r*r:=by rw[distSq_same];exact OrderedRing.mul_pos hr hr
     have hrs:distSq (linePath x y s) (linePath x y t)<r*r:=by
       have h1:0≤s-t:=by grind
       have h2:s-t<r0:=by grind
       have hm:=OrderedRing.mul_lt_mul_of_pos_right h2 (by grind:0<D+1)
       have heq:r0*(D+1)=r:=by unfold r0;grind
       rw[heq] at hm
       have hp:=OrderedRing.mul_nonneg h1 hD
       have he':(s-t)*D<r:=by grind
       have hsq:=OrderedRing.mul_pos (by grind:0<r-(s-t)*D) (by grind:0<r+(s-t)*D)
       rw[SmartNetworkRigidReverse.line_dist,←(distance_spec x y).2]
       change (s-t)*(s-t)*(D*D)<r*r;grind
     have h:=hlocal _ _ htu hsu hrt hrs
     have hdist:=distance_line x y t s hts
     have hbound:distance (f (linePath x y t)) (f (linePath x y s))≤c'*(s-t)*D:=by
       apply (distance_le_iff _ _ _ (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hc' (by grind)) hD)).mpr
       rw[SmartNetworkRigidReverse.line_dist,←(distance_spec x y).2] at h
       change distSq (f (linePath x y t)) (f (linePath x y s))≤(c'*(s-t)*D)*(c'*(s-t)*D)
       grind
     have ht:=distance_triangle (f (linePath x y a)) (f (linePath x y t)) (f (linePath x y s))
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
#print axioms SmartNetworkIntegral.local_interval_bound
inductive UpperCost (r:K→K):K→K→K→Prop
 | nil (a):UpperCost r a a 0
 | cons (a t b c C:K)(hat:a≤t)(htb:t≤b)(hc:0≤c)
   (hBound:∀s,a<s→s<t→r s≤c)(hrest:UpperCost r t b C):UpperCost r a b (c*(t-a)+C)
omit [CompleteOrder K] in
theorem upper_cost_nonneg (r:K→K)(a b C:K)(h:UpperCost r a b C):0≤C:=by
 induction h with
 | nil=>grind
 | cons a t b c C hat htb hc _ _ ih=>
   have hm:=OrderedRing.mul_nonneg hc (by grind:0≤t-a)
   grind
omit [CompleteOrder K] in
theorem upper_cost_order (r:K→K)(a b C:K)(h:UpperCost r a b C):a≤b:=by
 cases h with
 | nil=>grind
 | cons a t b c C hat htb _ _ _=>grind
omit [CompleteOrder K] in
theorem constant_upper_cost (r:K→K)(c:K)(hc:0≤c)(h:∀t:K,0<t→t<1→r t≤c):UpperCost r 0 1 c:=by
 have h0:=UpperCost.cons (r:=r) 0 1 1 c 0 (by grind) (by grind) hc h (UpperCost.nil _)
 have he:c*(1-0)+0=c:=by grind
 rw[he] at h0;exact h0
theorem upper_cost_inf (r:K→K)(hne:∃C,UpperCost r 0 1 C):
 ∃I:K,0≤I∧(∀C,UpperCost r 0 1 C→I≤C)∧∀b:K,(∀C,UpperCost r 0 1 C→b≤C)→b≤I:=by
 let neg:=fun v:K=>∃C,UpperCost r 0 1 C∧v= -C
 obtain ⟨C,hC⟩:=hne
 have hne':neg (-C):=⟨C,hC,rfl⟩
 have hupper:∀v,neg v→v≤0:=by
   rintro v ⟨C,hC,rfl⟩
   have h:=upper_cost_nonneg r 0 1 C hC;grind
 obtain ⟨M,hM,hmin⟩:=CompleteOrder.supremum neg ⟨_,hne'⟩ ⟨0,hupper⟩
 refine ⟨-M,?_,?_,?_⟩
 · have h:=hmin 0 hupper;grind
 · intro C hC
   have h:=hM (-C) ⟨C,hC,rfl⟩;grind
 · intro b hb
   have h:=hmin (-b) (by rintro v ⟨C,hC,rfl⟩;have:=hb C hC;grind)
   grind
noncomputable def upperIntegral (r:K→K):K:=by
 classical
 exact if h:∃C,UpperCost r 0 1 C then Classical.choose (upper_cost_inf r h) else 0
theorem upper_integral_spec (r:K→K)(hne:∃C,UpperCost r 0 1 C):
 0≤upperIntegral r∧(∀C,UpperCost r 0 1 C→upperIntegral r≤C)∧∀b:K,(∀C,UpperCost r 0 1 C→b≤C)→b≤upperIntegral r:=by
 classical
 unfold upperIntegral;rw[dif_pos hne]
 exact Classical.choose_spec (upper_cost_inf r hne)
noncomputable def arcUpperIntegral {n:Nat}(rho:Vec (K:=K) n→K)(x y:Vec (K:=K) n):K:=
 upperIntegral (fun t=>rho (linePath x y t))*distance x y
theorem arc_upper_budget {n:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hBound:∀x,U x→rho x≤L):SegmentBudget U rho (arcUpperIntegral rho):=by
 intro x y hs
 let r:=fun t=>rho (linePath x y t)
 have hnon:∃C,UpperCost r 0 1 C:=⟨L,constant_upper_cost r L hL (fun t ht0 ht1=>hBound _ (hs.2.2 t ht0 ht1))⟩
 have hi:=upper_integral_spec r hnon
 have hd:0≤distance x y:=(distance_spec x y).1
 refine ⟨OrderedRing.mul_nonneg hi.1 hd,?_⟩
 intro c hc h
 have hh:=hi.2.1 c (constant_upper_cost r c hc h)
 exact OrderedRing.mul_le_mul_of_nonneg_right hh hd
theorem arc_cost_dominates {n d:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)
 (f:Vec (K:=K) n→Vec (K:=K) d)(L:K)(hL:0≤L)(hG:GlobalLip (Closure U) f L)
 (x y:Vec (K:=K) n)(hxy:Legal U (x,y))
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))(hBound:∀u,U u→Lf u≤rho u)
 (a b C:K)(h:UpperCost (fun t=>rho (linePath x y t)) a b C)(ha:0≤a)(hb:b≤1):
 distance (f (linePath x y a)) (f (linePath x y b))≤C*distance x y:=by
 induction h with
 | nil=>rw[distance_self];grind
 | cons a t b c C hat htb hc hupper hrest ih=>
   have h1:=local_interval_bound U f L hL hG x y hxy a t c ha hat (by grind) hc Lf hExact
     (fun s hs hst=>by have h1:=hBound _ (hxy.2.2 s (by grind) (by grind));have h2:=hupper s hs hst;grind)
   have h2:=ih (by grind) hb
   have htri:=distance_triangle (f (linePath x y a)) (f (linePath x y t)) (f (linePath x y b))
   grind
theorem arc_upper_forward {n d:Nat}(U:Vec (K:=K) n→Prop)(rho:Vec (K:=K) n→K)
 (f:Vec (K:=K) n→Vec (K:=K) d)(L M:K)(hL:0≤L)(hM:0≤M)(hG:GlobalLip (Closure U) f L)
 (x y:Vec (K:=K) n)(hxy:Legal U (x,y))
 (Lf:Vec (K:=K) n→K)(hExact:∀u,U u→ExactLip U f u (Lf u))(hBound:∀u,U u→Lf u≤rho u)
 (hRho:∀u,U u→rho u≤M):
 distSq (f x) (f y)≤arcUpperIntegral rho x y*arcUpperIntegral rho x y:=by
 let r:=fun t=>rho (linePath x y t)
 have hne:∃C,UpperCost r 0 1 C:=⟨M,constant_upper_cost r M hM (fun t ht0 ht1=>hRho _ (hxy.2.2 t ht0 ht1))⟩
 have hi:=upper_integral_spec r hne
 let D:=distance x y
 have hD:0≤D:=(distance_spec x y).1
 by_cases hd:D=0
 · have he:distSq x y=0:=by have h: D*D=distSq x y:=(distance_spec x y).2;grind
   have hxy':x=y:=distZero _ _ (by grind)
   rw[hxy',distSq_same];exact sq_nonneg _
 have hDp:0<D:=by grind
 let S:=distance (f x) (f y)
 have hl:∀C,UpperCost r 0 1 C→S/D≤C:=by
   intro C hC
   have hh:=arc_cost_dominates U rho f L hL hG x y hxy Lf hExact hBound 0 1 C hC (by grind) (by grind)
   rw[SmartNetworkRigidReverse.line_zero,SmartNetworkRigidReverse.line_one] at hh
   have he:(S/D)*D=S:=by grind
   by_cases h:S/D≤C
   · exact h
   · have hm:=OrderedRing.mul_lt_mul_of_pos_right (by grind:C<S/D) hDp
     rw[he] at hm;change S≤C*D at hh;grind
 have hll:=hi.2.2 (S/D) hl
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right hll hD
 have he:(S/D)*D=S:=by grind
 rw[he] at hh
 have hsq:=square_mono S (upperIntegral r*D) (distance_spec _ _).1 hh
 rw[(distance_spec (f x) (f y)).2] at hsq
 exact hsq
#print axioms SmartNetworkIntegral.arc_upper_forward
end Field
end SmartNetworkIntegral
