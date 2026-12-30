import SmartSlopeChains
namespace SmartGradientCones
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential SmartNetworkContinuousGlue SmartNetworkIntegralSymm SmartPathCriterion SmartPathRestriction SmartFan SmartSlopeChains SmartNetworkGlueComplete
set_option maxHeartbeats 500000
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
def DifferentiableScalar {n:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)(grad:Vec (K:=K) n→Vec (K:=K) n):Prop:=
 ∀x,U x→∀e:K,0<e→∃r:K,0<r∧∀y,U y→distSq y x<r*r→
 -(e*distance y x)≤f y-f x-dot (grad x) (subV y x)∧f y-f x-dot (grad x) (subV y x)≤e*distance y x
def ContinuousGradient {n:Nat}(U:Vec (K:=K) n→Prop)(grad:Vec (K:=K) n→Vec (K:=K) n):Prop:=
 ∀x,U x→∀e:K,0<e→∃r:K,0<r∧∀y,U y→distSq y x<r*r→distance (grad y) (grad x)<e
theorem dot_normD_bound {n:Nat}(a b:Vec (K:=K) n):
 -(normD a*normD b)≤dot a b∧dot a b≤normD a*normD b:=by
 have h:=cauchy_square a b
 have ha:=normD_spec a
 have hb:=normD_spec b
 rw[←ha.2,←hb.2] at h
 have hp:=OrderedRing.mul_nonneg ha.1 hb.1
 exact ⟨by have h1:=sq_le_sign (-(dot a b)) _ hp (by grind);grind,sq_le_sign _ _ hp (by grind)⟩
theorem normD_difference_bound {n:Nat}(a b:Vec (K:=K) n):normD a≤normD b+distance a b:=by
 have h:=distance_triangle a b (zeroVec (K:=K) (d:=n));exact (by unfold normD;grind)
theorem gradient_close_norm {n:Nat}(U:Vec (K:=K) n→Prop)(grad:Vec (K:=K) n→Vec (K:=K) n)
 (h:ContinuousGradient U grad):RelativeContinuous U (fun x=>normD (grad x)):=by
 intro x hx e he
 obtain ⟨r,hr,hR⟩:=h x hx e he
 refine ⟨r,hr,?_⟩
 intro y hy hdy
 have h1:=normD_difference_bound (grad y) (grad x)
 have h2:=normD_difference_bound (grad x) (grad y)
 rw[distance_symm (grad x)] at h2
 have hd:=hR y hy hdy
 unfold Near;grind
theorem derivative_direction_witness {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (f:Vec (K:=K) n→K)(grad:Vec (K:=K) n→Vec (K:=K) n)(hDiff:DifferentiableScalar U f grad)
 (x:Vec (K:=K) n)(hx:U x)(hGrad:0<normD (grad x))(e R:K)(he:0<e)(hR:0<R):
 ∃y,U y∧0<distance y x∧distSq y x<R*R∧(normD (grad x)-e)*distance y x≤f y-f x:=by
 let g:=grad x
 let G:=normD g
 have hG:0<G:=hGrad
 obtain ⟨r,hr,hDiffR⟩:=hDiff x hx e he
 obtain ⟨s,hs,hU⟩:=hOpen x hx
 obtain ⟨d,hd,hdr,hds⟩:=minpos r s hr hs
 obtain ⟨δ,hδ,hδd,hδR⟩:=minpos d R hd hR
 let q:=scaleV (1/G) g
 have hq:norm2 q=1:=by
   unfold q;rw[norm_scale,←(normD_spec g).2]
   change (1/G)*(1/G)*(G*G)=1;grind
 let y:=addV x (scaleV δ q)
 have hyq:subV y x=scaleV δ q:=by funext i;unfold y addV subV scaleV;grind
 have hyD:distSq y x=δ*δ:=by rw[dist_norm,hyq,norm_scale,hq];grind
 have hyDist:distance y x=δ:=positive_square_unique _ _ (distance_spec _ _).1 (by grind) (by rw[(distance_spec _ _).2,hyD])
 have hyU:U y:=hU y (by rw[hyD];have hp:=OrderedRing.mul_pos (by grind:0<s-δ) (by grind:0<s+δ);grind)
 have hdy:distSq y x<r*r:=by rw[hyD];have hp:=OrderedRing.mul_pos (by grind:0<r-δ) (by grind:0<r+δ);grind
 have hdyR:distSq y x<R*R:=by rw[hyD];have hp:=OrderedRing.mul_pos (by grind:0<R-δ) (by grind:0<R+δ);grind
 have hgDot:dot (grad x) (subV y x)=δ*G:=by
   rw[hyq,dot_symm (grad x) (scaleV δ q)]
   unfold scaleV
   rw[dot_scale,dot_symm q]
   change δ*dot g q=δ*G
   unfold q;rw[dot_symm g];unfold scaleV;rw[dot_scale]
   change δ*((1/G)*norm2 g)=δ*G
   rw[←(normD_spec g).2]
   change δ*((1/G)*(G*G))=δ*G;grind
 have h:=hDiffR y hyU hdy
 rw[hyDist,hgDot] at h
 refine ⟨y,hyU,by rw[hyDist];exact hδ,hdyR,?_⟩
 rw[hyDist]
 change (G-e)*δ≤f y-f x;grind
theorem local_lip_gradient_lower {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (f:Vec (K:=K) n→K)(grad:Vec (K:=K) n→Vec (K:=K) n)(Lu:Vec (K:=K) n→K)
 (hDiff:DifferentiableScalar U f grad)(hExact:∀x,U x→ExactLip U (scalarMap f) x (Lu x)):
 ∀x,U x→normD (grad x)≤Lu x:=by
 intro x hx
 by_cases h:normD (grad x)≤Lu x
 · exact h
 · exfalso
   let G:=normD (grad x)
   have hG:0<G:=by have:=(hExact x hx).1;unfold G;grind
   let c:=(G+Lu x)/2
   have hc:Lu x<c:=by unfold c G;grind
   have hc0:0≤c:=by have:=(hExact x hx).1;unfold c;grind
   let e:=(G-c)/2
   have he:0<e:=positive_div _ _ (by unfold c G;grind) (by grind)
   obtain ⟨r,hr,hR⟩:=scalar_local_abs U f x c hc0 ((hExact x hx).2.1 c hc)
   obtain ⟨y,hy,hd,hdR,hDy⟩:=derivative_direction_witness U hOpen f grad hDiff x hx hG e r he hr
   have h:=hR y x hy hx hdR (by rw[distSq_same];exact OrderedRing.mul_pos hr hr)
   have hp:=OrderedRing.mul_pos (by unfold e c G;grind:0<G-e-c) hd
   grind
#print axioms SmartGradientCones.local_lip_gradient_lower
theorem gradient_line_bound {n:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)
 (grad:Vec (K:=K) n→Vec (K:=K) n)(hDiff:DifferentiableScalar U f grad)
 (L C:K)(hL:0≤L)(hC:0≤C)(hG:GlobalLip (Closure U) (scalarMap f) L)
 (x y:Vec (K:=K) n)(hpath:∀t:K,0≤t→t≤1→U (linePath x y t))
 (hNorm:∀t:K,0≤t→t≤1→normD (grad (linePath x y t))≤C):
 -(C*distance x y)≤f y-f x∧f y-f x≤C*distance x y:=by
 let D:=distance x y
 have hD:0≤D:=(distance_spec x y).1
 let g:=fun t=>f (linePath x y t)
 have hGlob:∀s t:K,0≤s→s≤t→t≤1→ -(L*D)*(t-s)≤g t-g s∧g t-g s≤(L*D)*(t-s):=by
   intro s t hs hst ht
   have h:=scalar_global_abs (Closure U) f L hL hG (linePath x y t) (linePath x y s)
     (closure_inside _ _ (hpath t (by grind) ht)) (closure_inside _ _ (hpath s hs (by grind)))
   rw[distance_symm (linePath x y t),distance_line x y s t hst] at h
   unfold g;change -(L*((t-s)*D))≤f (linePath x y t)-f (linePath x y s)∧f (linePath x y t)-f (linePath x y s)≤L*((t-s)*D) at h
   grind
 have hApprox:∀e:K,0<e→ -(C+e)*D≤f y-f x∧f y-f x≤(C+e)*D:=by
   intro e he
   let c:=C+e
   have hc:0≤c:=by unfold c;grind
   have hLoc:∀t:K,0≤t→t<1→∃r:K,0<r∧∀s,t≤s→s≤1→s<t+r→
     -(c*D)*(s-t)≤g s-g t∧g s-g t≤(c*D)*(s-t):=by
     intro t ht ht1
     obtain ⟨r,hr,hR⟩:=hDiff _ (hpath t ht (by grind)) e he
     let δ:=r/(D+1)
     have hδ:0<δ:=positive_div _ _ hr (by grind)
     refine ⟨δ,hδ,?_⟩
     intro s hts hs1 hsr
     have hLegal:Legal U (x,y):=⟨closure_inside _ _ (by rw[←SmartNetworkRigidReverse.line_zero x y];exact hpath 0 (by grind) (by grind)),
       closure_inside _ _ (by rw[←SmartNetworkRigidReverse.line_one x y];exact hpath 1 (by grind) (by grind)),
       fun t ht0 ht1=>hpath t (by grind) (by grind)⟩
     have hd:distSq (linePath x y s) (linePath x y t)<r*r:=by
       rw[distSymm];exact line_near_parameter x y r hr s t hts (by unfold δ at hsr;grind)
     have hh:=hR (linePath x y s) (hpath s (by grind) hs1) hd
     have hd1:=dot_normD_bound (grad (linePath x y t)) (subV (linePath x y s) (linePath x y t))
     rw[normD_sub] at hd1
     rw[distance_symm (linePath x y s),distance_line x y t s hts] at hh hd1
     have hnorm:=hNorm t ht (by grind)
     have hprod:=OrderedRing.mul_nonneg (by grind:0≤s-t) hD
     have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hnorm hprod
     change normD (grad (linePath x y t))*((s-t)*D)≤C*((s-t)*D) at hmul
     unfold c g;grind
   have hplus:=interval_local_to_global g 0 1 (c*D) (L*D) (by grind) (OrderedRing.mul_nonneg hc hD) (OrderedRing.mul_nonneg hL hD)
     (fun s t hs hst ht=>(hGlob s t hs hst ht).2)
     (fun t ht ht1=>by obtain ⟨r,hr,hR⟩:=hLoc t ht ht1;exact ⟨r,hr,fun s hs hs1 hsr=>(hR s hs hs1 hsr).2⟩)
   have hminus:=interval_local_to_global (fun t=> -g t) 0 1 (c*D) (L*D) (by grind) (OrderedRing.mul_nonneg hc hD) (OrderedRing.mul_nonneg hL hD)
     (fun s t hs hst ht=>by have hh:=(hGlob s t hs hst ht).1;grind)
     (fun t ht ht1=>by obtain ⟨r,hr,hR⟩:=hLoc t ht ht1;exact ⟨r,hr,fun s hs hs1 hsr=>by have hh:=(hR s hs hs1 hsr).1;grind⟩)
   unfold g at hplus hminus
   rw[SmartNetworkRigidReverse.line_zero,SmartNetworkRigidReverse.line_one] at hplus hminus
   unfold c at hplus hminus
   change -(C+e)*D≤f y-f x∧f y-f x≤(C+e)*D
   grind
 constructor
 · by_cases h:-(C*D)≤f y-f x
   · exact h
   · let e:=(-(C*D)-(f y-f x))/(2*(D+1))
     have he:0<e:=positive_div _ _ (by grind) (by grind)
     have hE:=hApprox e he
     have heq:e*(2*(D+1))=-(C*D)-(f y-f x):=by unfold e;grind
     have hp:=OrderedRing.mul_pos he (by grind:0<D+2);grind
 · by_cases h:f y-f x≤C*D
   · exact h
   · let e:=(f y-f x-C*D)/(2*(D+1))
     have he:0<e:=positive_div _ _ (by grind) (by grind)
     have hE:=hApprox e he
     have heq:e*(2*(D+1))=f y-f x-C*D:=by unfold e;grind
     have hp:=OrderedRing.mul_pos he (by grind:0<D+2);grind
theorem local_lip_gradient_upper {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (f:Vec (K:=K) n→K)(grad:Vec (K:=K) n→Vec (K:=K) n)(Lu:Vec (K:=K) n→K)
 (L:K)(hL:0≤L)(hG:GlobalLip (Closure U) (scalarMap f) L)
 (hDiff:DifferentiableScalar U f grad)(hCont:ContinuousGradient U grad)
 (hExact:∀x,U x→ExactLip U (scalarMap f) x (Lu x)):
 ∀x,U x→Lu x≤normD (grad x):=by
 intro x hx
 let G:=normD (grad x)
 have hN:0≤G:=(normD_spec _).1
 apply exact_upper U (scalarMap f) x (Lu x) G (hExact x hx) hN
 intro c hc
 let e:=(c-G)/2
 have he:0<e:=positive_div _ _ (by grind) (by grind)
 obtain ⟨r,hr,hR⟩:=hCont x hx e he
 obtain ⟨s,hs,hS⟩:=hOpen x hx
 obtain ⟨q,hq,hqr,hqs⟩:=minpos r s hr hs
 have hqr':=square_mono q r (by grind) (by grind)
 have hqs':=square_mono q s (by grind) (by grind)
 refine ⟨q,hq,?_⟩
 intro y z hy hz hdy hdz
 let path:=linePath y z
 have hpath:∀t:K,0≤t→t≤1→U (path t):=fun t ht0 ht1=>hS _ (by
   have h:=line_in_ball y z x q t ht0 ht1 hdy hdz;grind)
 have hNorm:∀t:K,0≤t→t≤1→normD (grad (path t))≤G+e:=by
   intro t ht0 ht1
   have hd:distSq (path t) x<r*r:=by have h:=line_in_ball y z x q t ht0 ht1 hdy hdz;unfold path;grind
   have h:=hR _ (hpath t ht0 ht1) hd
   have hh:=normD_difference_bound (grad (path t)) (grad x)
   unfold G;grind
 have hC:0≤G+e:=by grind
 have h:=gradient_line_bound U f grad hDiff L (G+e) hL hC hG y z hpath hNorm
 have hn:=distance_spec y z
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (by unfold e;grind:G+e≤c) hn.1
 have hp:=OrderedRing.mul_nonneg (by grind:0≤c*distance y z-(f y-f z)) (by grind:0≤c*distance y z+(f y-f z))
 rw[scalar_distSq,←hn.2];grind
theorem local_lip_gradient_exact {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (f:Vec (K:=K) n→K)(grad:Vec (K:=K) n→Vec (K:=K) n)(Lu:Vec (K:=K) n→K)
 (L:K)(hL:0≤L)(hG:GlobalLip (Closure U) (scalarMap f) L)
 (hDiff:DifferentiableScalar U f grad)(hCont:ContinuousGradient U grad)
 (hExact:∀x,U x→ExactLip U (scalarMap f) x (Lu x)):
 ∀x,U x→Lu x=normD (grad x):=by
 intro x hx
 have h1:=local_lip_gradient_lower U hOpen f grad Lu hDiff hExact x hx
 have h2:=local_lip_gradient_upper U hOpen f grad Lu L hL hG hDiff hCont hExact x hx
 grind
#print axioms SmartGradientCones.local_lip_gradient_exact
end Field
end SmartGradientCones
