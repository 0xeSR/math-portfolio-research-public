
import SmartGradientCones
namespace SmartConeSteps
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential SmartNetworkContinuousGlue SmartNetworkIntegralSymm SmartPathCriterion SmartPathRestriction SmartFan SmartSlopeChains SmartGradientCones SmartNetworkGlueComplete
set_option maxHeartbeats 500000
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
def ConeEnvelope {n:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K):Prop:=
 ∀x,U x→∀δ:K,0<δ→(∀z,distSq z x≤δ*δ→U z)→∀w,distSq w x=δ*δ→
 (∀y,distSq y x=δ*δ→f y≤f w)→∀z,distSq z x≤δ*δ→
 f z≤f x+((f w-f x)/δ)*distance z x
theorem sphere_maximum {n:Nat}(U:Vec (K:=K) (n+1)→Prop)
 (A B:K)(hAB:A≤B)(hX:∀z,Closure U z→Cube A B z)
 (f:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
 (hG:GlobalLip (Closure U) (scalarMap f) L)
 (x:Vec (K:=K) (n+1))(hx:U x)(δ:K)(hδ:0<δ)(hBall:∀z,distSq z x≤δ*δ→U z):
 ∃w,U w∧distSq w x=δ*δ∧∀y,distSq y x=δ*δ→f y≤f w:=by
 classical
 let w:=shift x 0 δ
 have hw:distSq w x=δ*δ:=by unfold w;rw[shift_dist]
 have hDist:∀y,distSq y x=δ*δ→distance y x=δ:=by
   intro y hy
   exact positive_square_unique _ _ (distance_spec _ _).1 (by grind) (by rw[(distance_spec _ _).2,hy])
 let P:K→Prop:=fun v=>∃y,distSq y x=δ*δ∧v=f y
 have hP:P (f w):=⟨w,hw,rfl⟩
 have hUpper:∀v,P v→v≤f x+L*δ:=by
   rintro v ⟨y,hy,rfl⟩
   have h:=scalar_global_abs (Closure U) f L hL hG y x (closure_inside U y (hBall y (by grind))) (closure_inside U x hx)
   rw[hDist y hy] at h;grind
 obtain ⟨M,hM,hMmin⟩:=CompleteOrder.supremum P ⟨_,hP⟩ ⟨_,hUpper⟩
 have happrox:∀k:Nat,∃y,distSq y x=δ*δ∧M-rad (K:=K) k<f y:=by
   intro k
   by_cases h:∃y,distSq y x=δ*δ∧M-rad (K:=K) k<f y
   · exact h
   · exfalso
     have hh:=hMmin (M-rad (K:=K) k) (by
       rintro v ⟨z,hz,rfl⟩
       by_cases hh:f z≤M-rad (K:=K) k
       · exact hh
       · exact False.elim (h ⟨z,hz,by grind⟩))
     have:=rad_pos (K:=K) k;grind
 let a:=fun k=>Classical.choose (happrox k)
 have ha:∀k,distSq (a k) x=δ*δ∧M-rad (K:=K) k<f (a k):=fun k=>Classical.choose_spec (happrox k)
 have haf:∀k,f (a k)≤M:=fun k=>hM _ ⟨a k,(ha k).1,rfl⟩
 have haU:∀k,U (a k):=fun k=>hBall _ (by have:=(ha k).1;grind)
 obtain ⟨y,hyC,hCluster⟩:=cluster_exists a A B hAB (fun k=>hX _ (closure_inside U _ (haU k)))
 have hy:Closure U y:=cluster_in_closure U a (fun k=>closure_inside U _ (haU k)) y hCluster
 have hsmall:=cluster_distance a y hCluster
 have hdy:distance y x=δ:=by
   by_cases h:distance y x=δ
   · exact h
   · exfalso
     let e:=if distance y x<δ then δ-distance y x else distance y x-δ
     have he:0<e:=by unfold e;split <;> grind
     obtain ⟨k,_,hk⟩:=hsmall (e/2) (by grind) 0
     have hd:=hDist (a k) (ha k).1
     have h1:=distance_triangle y (a k) x
     have h2:=distance_triangle (a k) y x
     rw[distance_symm y (a k),hd] at h1
     rw[hd] at h2
     unfold e at hk;split at hk <;> grind
 have hsy:distSq y x=δ*δ:=by rw[←(distance_spec y x).2,hdy]
 have hfa:f y=M:=by
   by_cases he:f y=M
   · exact he
   · let e:=if f y<M then M-f y else f y-M
     have he':0<e:=by unfold e;split <;> grind
     let r0:=e/(4*(L+1))
     have hr0:0<r0:=positive_div _ _ he' (by grind)
     obtain ⟨N,hN⟩:=rad_tiny (e/4) (by grind)
     obtain ⟨k,hk,hd⟩:=hsmall r0 hr0 N
     have hfnear:=scalar_global_abs (Closure U) f L hL hG (a k) y (closure_inside U _ (haU k)) hy
     have hm:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:distance (a k) y≤r0) hL
     have heq:r0*(4*(L+1))=e:=by unfold r0;grind
     have hR:=rad_mono (K:=K) hk
     have hh:=(ha k).2
     have hh':=haf k
     unfold e at heq hN
     split at heq <;> grind only
 exact ⟨y,hBall y (by grind),hsy,fun z hz=>by rw[hfa];exact hM _ ⟨z,hz,rfl⟩⟩
#print axioms sphere_maximum

theorem envelope_slope_step {n:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (A B:K)(hAB:A≤B)(hX:∀z,Closure U z→Cube A B z)
 (f:Vec (K:=K) (n+1)→K)(grad:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))
 (Lu:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)(hG:GlobalLip (Closure U) (scalarMap f) L)
 (hDiff:DifferentiableScalar U f grad)(hNorm:∀x,U x→Lu x=normD (grad x))
 (hExact:∀x,U x→ExactLip U (scalarMap f) x (Lu x))(hCone:ConeEnvelope U f):
 SlopeStep U f Lu:=by
 intro x hx hLu δ hδ hBall
 obtain ⟨w,hw,hws,hmax⟩:=sphere_maximum U A B hAB hX f L hL hG x hx δ hδ hBall
 let S:=(f w-f x)/δ
 have hSeq:S*δ=f w-f x:=by unfold S;grind
 have hConeR:=hCone x hx δ hδ hBall w hws hmax
 have hS:Lu x≤S:=by
   by_cases h:Lu x≤S
   · exact h
   · exfalso
     let e:=(Lu x-S)/2
     have he:0<e:=positive_div _ _ (by grind) (by grind)
     have hgrad:0<normD (grad x):=by rw[←hNorm x hx];exact hLu
     obtain ⟨z,hz,hd,hdz,hgain⟩:=derivative_direction_witness U hOpen f grad hDiff x hx hgrad e δ he hδ
     rw[←hNorm x hx] at hgain
     have hup:=hConeR z (by grind)
     change f z≤f x+S*distance z x at hup
     have hp:=OrderedRing.mul_pos (by unfold e;grind:0<Lu x-e-S) hd
     grind
 have hSw:S≤Lu w:=by
   by_cases h:S≤Lu w
   · exact h
   · exfalso
     let c:=(S+Lu w)/2
     have hc:0≤c:=by have:=(hExact w hw).1;unfold c;grind
     have hcw:Lu w<c:=by unfold c;grind
     obtain ⟨r,hr,hR⟩:=scalar_local_abs U f w c hc ((hExact w hw).2.1 c hcw)
     let θ:=r/(2*(r+δ+1))
     have hθ:0<θ:=positive_div _ _ hr (by grind)
     have hθeq:θ*(2*(r+δ+1))=r:=by unfold θ;grind
     have hθ1:θ<1:=by
       by_cases hh:θ<1
       · exact hh
       · have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:1≤θ) (by grind:0≤2*(r+δ+1))
         grind only
     let z:=linePath x w (1-θ)
     have hdist:distance x w=δ:=by
       rw[distance_symm];exact positive_square_unique _ _ (distance_spec _ _).1 (by grind) (by rw[(distance_spec _ _).2,hws])
     have hzw:distance z w=θ*δ:=by
       have hh:=distance_line x w (1-θ) 1 (by grind)
       rw[SmartNetworkRigidReverse.line_one,hdist] at hh
       unfold z;grind only
     have hzx:distance z x=(1-θ)*δ:=by
       have hh:=distance_line x w 0 (1-θ) (by grind)
       rw[SmartNetworkRigidReverse.line_zero,hdist] at hh
       unfold z;rw[distance_symm];grind only
     have hzd:distSq z x≤δ*δ:=by
       rw[←(distance_spec z x).2,hzx]
       have hm:=OrderedRing.mul_le_mul_of_nonneg_right (by grind:1-θ≤1) (by grind:0≤δ)
       have hp:=OrderedRing.mul_nonneg (by grind:0≤1-θ) (by grind:0≤δ)
       exact square_mono _ _ hp (by grind)
     have hz:U z:=hBall z hzd
     have hnear:distSq z w<r*r:=by
       apply (distance_lt_sq_iff z w r hr).mp
       rw[hzw]
       have hp:=OrderedRing.mul_pos hθ (by grind:0<2*r+δ+2)
       grind
     have hloc:=hR w z hw hz (by rw[distSq_same];exact OrderedRing.mul_pos hr hr) hnear
     rw[distance_symm w z,hzw] at hloc
     have hcone:=hConeR z hzd
     change f z≤f x+S*distance z x at hcone
     rw[hzx] at hcone
     have hp:=OrderedRing.mul_pos (by unfold c;grind:0<S-c) (OrderedRing.mul_pos hθ hδ)
     grind
 refine ⟨w,hw,hws,by grind,?_⟩
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right hS (by grind:0≤δ);grind
#print axioms envelope_slope_step

theorem negative_gradient {n:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)(grad:Vec (K:=K) n→Vec (K:=K) n)
 (hDiff:DifferentiableScalar U f grad):
 DifferentiableScalar U (fun x=> -f x) (fun x=>scaleV (-1) (grad x)):=by
 intro x hx e he
 obtain ⟨r,hr,hR⟩:=hDiff x hx e he
 refine ⟨r,hr,?_⟩
 intro y hy hd
 have h:=hR y hy hd
 have hdot:dot (scaleV (-1) (grad x)) (subV y x)= -(dot (grad x) (subV y x)):=by
   unfold scaleV;rw[dot_scale];grind
 rw[hdot];grind
theorem negative_gradient_norm {n:Nat}(g:Vec (K:=K) n):normD (scaleV (-1) g)=normD g:=by
 apply positive_square_unique _ _ (normD_spec _).1 (normD_spec _).1
 rw[(normD_spec _).2,(normD_spec _).2,norm_scale];grind
theorem scalar_tight_from_C1_cone_envelopes {n:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p0:Vec (K:=K) (n+1))(hp0:U p0)
 (A B:K)(hAB:A≤B)(hX:∀z,Closure U z→Cube A B z)
 (f:Vec (K:=K) (n+1)→K)(grad:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))
 (Lu:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)(hG:GlobalLip (Closure U) (scalarMap f) L)
 (hDiff:DifferentiableScalar U f grad)(hCont:ContinuousGradient U grad)
 (hExact:∀x,U x→ExactLip U (scalarMap f) x (Lu x))
 (hCone:ConeEnvelope U f)(hConeNeg:ConeEnvelope U (fun x=> -f x)):
 TightMap (Closure U) U (Boundary U) (scalarMap f) Lu:=by
 have hNorm:=local_lip_gradient_exact U hOpen f grad Lu L hL hG hDiff hCont hExact
 have hLuCont:RelativeContinuous U Lu:=by
   intro x hx e he
   obtain ⟨r,hr,hR⟩:=gradient_close_norm U grad hCont x hx e he
   refine ⟨r,hr,?_⟩
   intro y hy hdy
   have h:=hR y hy hdy
   unfold Near at h ⊢
   rw[hNorm y hy,hNorm x hx];exact h
 have hStep:=envelope_slope_step U hOpen A B hAB hX f grad Lu L hL hG hDiff hNorm hExact hCone
 have hStepNeg:=envelope_slope_step U hOpen A B hAB hX (fun x=> -f x) (fun x=>scaleV (-1) (grad x)) Lu L hL
   (scalar_neg_global (Closure U) f L hG) (negative_gradient U f grad hDiff)
   (fun x hx=>by rw[negative_gradient_norm,hNorm x hx])
   (scalar_neg_exact U f Lu hExact) hConeNeg
 exact scalar_tight_from_two_sided_slopes U hOpen p0 hp0 A B hAB hX f Lu L hL hG hExact hLuCont hStep hStepNeg
#print axioms scalar_tight_from_C1_cone_envelopes

def ComparisonConesAbove {n:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K):Prop:=
 ∀V:Vec (K:=K) n→Prop,OpenSet V→(∀z,Closure V z→U z)→
 ∀c:Vec (K:=K) n,¬V c→∀a b:K,
 (∀z,Boundary V z→f z≤a+b*distance z c)→∀z,V z→f z≤a+b*distance z c
theorem punctured_ball_open {n:Nat}(x:Vec (K:=K) n)(δ:K):
 OpenSet (fun z=>0<distance z x∧distance z x<δ):=by
 intro z hz
 let d:=distance z x
 have hd:0<d:=hz.1
 have hδ:d<δ:=hz.2
 obtain ⟨r,hr,hr1,hr2⟩:=minpos (d/2) ((δ-d)/2) (by grind) (by grind)
 refine ⟨r,hr,?_⟩
 intro y hy
 have hnear:distance y z<r:=(distance_lt_sq_iff _ _ _ hr).mpr hy
 have h1:=distance_triangle y z x
 have h2:=distance_triangle z y x
 rw[distance_symm z y] at h2
 change 0<distance y x∧distance y x<δ
 unfold d at *;grind
theorem punctured_ball_closure_bound {n:Nat}(x z:Vec (K:=K) n)(δ:K)
 (hz:Closure (fun y=>0<distance y x∧distance y x<δ) z):distance z x≤δ:=by
 by_cases h:distance z x≤δ
 · exact h
 · exfalso
   let r:=(distance z x-δ)/2
   have hr:0<r:=by unfold r;grind
   obtain ⟨y,hy,hdy⟩:=hz r hr
   have hnear:distance y z<r:=(distance_lt_sq_iff _ _ _ hr).mpr hdy
   have htri:=distance_triangle z y x
   rw[distance_symm z y] at htri
   unfold r at hnear
   have h':=hy.2;grind
theorem punctured_ball_boundary {n:Nat}(x z:Vec (K:=K) n)(δ:K)
 (hz:Boundary (fun y=>0<distance y x∧distance y x<δ) z):z=x∨distance z x=δ:=by
 have hD:=punctured_ball_closure_bound x z δ hz.1
 have hN:0≤distance z x:=(distance_spec _ _).1
 by_cases h:distance z x=0
 · left
   apply distZero
   rw[←(distance_spec z x).2,h];grind
 · right
   have hb:=hz.2
   change ¬(0<distance z x∧distance z x<δ) at hb
   grind
theorem comparison_cones_implies_envelope {n:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)
 (hCCA:ComparisonConesAbove U f):ConeEnvelope U f:=by
 intro x hx δ hδ hBall w hw hmax z hz
 let V:=fun y=>0<distance y x∧distance y x<δ
 have hOpen:OpenSet V:=punctured_ball_open x δ
 have hClose:∀y,Closure V y→U y:=by
   intro y hy
   exact hBall y ((distance_le_iff y x δ (by grind)).mp (punctured_ball_closure_bound x y δ hy))
 have hcenter:¬V x:=by unfold V;rw[distance_self];grind
 let S:=(f w-f x)/δ
 have hSeq:S*δ=f w-f x:=by unfold S;grind
 have hBD:∀y,Boundary V y→f y≤f x+S*distance y x:=by
   intro y hy
   obtain h|h:=punctured_ball_boundary x y δ hy
   · subst y;rw[distance_self];grind
   · have hs:distSq y x=δ*δ:=by rw[←(distance_spec y x).2,h]
     have hh:=hmax y hs
     rw[h];grind
 by_cases hv:V z
 · exact hCCA V hOpen hClose x hcenter (f x) S hBD z hv
 · have hDist:distance z x≤δ:=(distance_le_iff _ _ _ (by grind)).mpr hz
   have hN:0≤distance z x:=(distance_spec _ _).1
   by_cases h:distance z x=0
   · have he:z=x:=by apply distZero;rw[←(distance_spec z x).2,h];grind
     subst z;rw[distance_self];grind
   · have he:distance z x=δ:=by unfold V at hv;grind
     have hs:distSq z x=δ*δ:=by rw[←(distance_spec z x).2,he]
     have hh:=hmax z hs
     rw[he];change f z≤f x+S*δ;grind
theorem C1_comparison_cones_tight {n:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
 (p0:Vec (K:=K) (n+1))(hp0:U p0)
 (A B:K)(hAB:A≤B)(hX:∀z,Closure U z→Cube A B z)
 (f:Vec (K:=K) (n+1)→K)(grad:Vec (K:=K) (n+1)→Vec (K:=K) (n+1))
 (L:K)(hL:0≤L)(hG:GlobalLip (Closure U) (scalarMap f) L)
 (hDiff:DifferentiableScalar U f grad)(hCont:ContinuousGradient U grad)
 (hCCA:ComparisonConesAbove U f)(hCCB:ComparisonConesAbove U (fun x=> -f x)):
 TightMap (Closure U) U (Boundary U) (scalarMap f) (fun x=>normD (grad x)):=by
 have hGU:GlobalLip U (scalarMap f) L:=fun x y hx hy=>hG x y (closure_inside U x hx) (closure_inside U y hy)
 let Lu:=fun x=>Classical.choose (exact_lip_exists U (scalarMap f) L hL hGU x)
 have hExact:∀x,U x→ExactLip U (scalarMap f) x (Lu x):=fun x _=>Classical.choose_spec (exact_lip_exists U (scalarMap f) L hL hGU x)
 have hNorm:=local_lip_gradient_exact U hOpen f grad Lu L hL hG hDiff hCont hExact
 have hNormExact:∀x,U x→ExactLip U (scalarMap f) x (normD (grad x)):=by
   intro x hx
   rw[←hNorm x hx];exact hExact x hx
 exact scalar_tight_from_C1_cone_envelopes U hOpen p0 hp0 A B hAB hX f grad _ L hL hG hDiff hCont hNormExact
   (comparison_cones_implies_envelope U f hCCA) (comparison_cones_implies_envelope U (fun x=> -f x) hCCB)
#print axioms C1_comparison_cones_tight
end Field
end SmartConeSteps

