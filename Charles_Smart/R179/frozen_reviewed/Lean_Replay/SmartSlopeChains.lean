import SmartFan
namespace SmartSlopeChains
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkUnion SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkSequential SmartNetworkContinuousGlue SmartNetworkIntegralSymm SmartPathCriterion SmartPathRestriction SmartFan
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [CompleteOrder K]
def SlopeStep {n:Nat}(U:Vec (K:=K) n→Prop)(f Lu:Vec (K:=K) n→K):Prop:=
 ∀x,U x→0<Lu x→∀δ:K,0<δ→(∀y,distSq y x≤δ*δ→U y)→
 ∃y,U y∧distSq y x=δ*δ∧Lu x≤Lu y∧Lu x*δ≤f y-f x
omit [CompleteOrder K] in
theorem near_parameter_uniform {n:Nat}(r:K)(hr:0<r):
 ∃q:K,0<q∧∀x y:Vec (K:=K) n,VNear x y q→distSq x y<r*r:=by
 let S:=sumV (fun _:Fin n=>(1:K))
 have hS:0≤S:=sumV_nonneg _ (fun _=>by grind)
 let q:=r/(2*(S+1))
 have hq:0<q:=positive_div _ _ hr (by grind)
 refine ⟨q,hq,?_⟩
 intro x y h
 have hsum:distSq x y≤q*q*S:=by
   unfold distSq S
   rw[←sumV_mul_left]
   apply sumV_mono
   intro i
   have hh:=h i
   unfold Near at hh
   have hp:=OrderedRing.mul_pos (by grind:0<q-(y i-x i)) (by grind:0<q+(y i-x i))
   grind
 have heq:q*(2*(S+1))=r:=by unfold q;grind
 have h1:0≤q*S:=OrderedRing.mul_nonneg (by grind) hS
 have h2:0<q*(S+1):=OrderedRing.mul_pos hq (by grind)
 have h4:q*S<r:=by grind
 have hd:q<r:=by grind
 have hm:=OrderedRing.mul_lt_mul_of_pos_left h4 hq
 have hh:=OrderedRing.mul_lt_mul_of_pos_right hd hr
 grind
theorem cluster_distance {n:Nat}(a:Nat→Vec (K:=K) n)(y:Vec (K:=K) n)(h:Cluster a y):
 ∀r:K,0<r→∀N:Nat,∃k,N≤k∧distance (a k) y<r:=by
 intro r hr N
 obtain ⟨q,hq,hqR⟩:=near_parameter_uniform (n:=n) r hr
 obtain ⟨k,hk,hNear⟩:=h q hq N
 have hd:=hqR y (a k) hNear
 have hDist:distance y (a k)<r:=(distance_lt_sq_iff _ _ r hr).mpr hd
 rw[distance_symm] at hDist
 exact ⟨k,hk,hDist⟩
theorem cluster_in_closure {n:Nat}(U:Vec (K:=K) n→Prop)(a:Nat→Vec (K:=K) n)(hU:∀k,Closure U (a k))
 (y:Vec (K:=K) n)(h:Cluster a y):Closure U y:=by
 intro r hr
 obtain ⟨k,_,hd⟩:=cluster_distance a y h (r/2) (by grind) 0
 exact closure_contains_limit U y (a k) (hU k) r hr hd
theorem scalar_global_abs {n:Nat}(X:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)(L:K)(hL:0≤L)(hG:GlobalLip X (scalarMap f) L)
 (x y:Vec (K:=K) n)(hx:X x)(hy:X y):
 -(L*distance x y)≤f x-f y∧f x-f y≤L*distance x y:=by
 have h:=hG x y hx hy
 have hd:=distance_spec x y
 rw[scalar_distSq,←hd.2] at h
 have hh:=OrderedRing.mul_nonneg hL hd.1
 exact ⟨by have h':=sq_le_sign (-(f x-f y)) (L*distance x y) hh (by grind);grind,
   sq_le_sign _ _ hh (by grind)⟩
theorem scalar_local_abs {n:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)(x:Vec (K:=K) n)(c:K)(hc:0≤c)
 (h:LocalLip U (scalarMap f) x c):
 ∃r:K,0<r∧∀a b,U a→U b→distSq a x<r*r→distSq b x<r*r→
 -(c*distance a b)≤f a-f b∧f a-f b≤c*distance a b:=by
 obtain ⟨r,hr,hR⟩:=h
 refine ⟨r,hr,?_⟩
 intro a b ha hb hra hrb
 have h:=hR a b ha hb hra hrb
 have hd:=distance_spec a b
 rw[scalar_distSq,←hd.2] at h
 have hh:=OrderedRing.mul_nonneg hc hd.1
 exact ⟨by have h':=sq_le_sign (-(f a-f b)) (c*distance a b) hh (by grind);grind,
   sq_le_sign _ _ hh (by grind)⟩
theorem scalar_forward_comparison {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (A B:K)(hAB:A≤B)(hX:∀z,Closure U z→Cube A B z)
 (f g Lu Lv:Vec (K:=K) n→K)(L C:K)(hL:0≤L)(hC:0≤C)
 (hfG:GlobalLip (Closure U) (scalarMap f) L)(hgG:GlobalLip (Closure U) (scalarMap g) C)
 (hf:∀z,U z→ExactLip U (scalarMap f) z (Lu z))(hg:∀z,U z→ExactLip U (scalarMap g) z (Lv z))
 (hCont:RelativeContinuous U Lu)(hstep:SlopeStep U f Lu)
 (hbd:∀z,Boundary U z→f z=g z)(s:K)(hs:0<s)(hmax:∀z,U z→Lv z≤Lu z∨Lv z≤s)
 (x:Vec (K:=K) n)(hx:U x)(hsx:s<Lu x):f x≤g x:=by
 classical
 by_cases hbad:f x≤g x
 · exact hbad
 exfalso
 let α:=Lu x
 have hα:0<α:=by unfold α;grind
 let gap:=f x-g x
 have hgap:0<gap:=by unfold gap;grind
 let D0:=sumV (fun _:Fin n=>(B-A)*(B-A))
 have hD0:0≤D0:=sumV_nonneg _ (fun _=>sq_nonneg _)
 let M0:=L*(D0+1)
 have hM0:0≤M0:=OrderedRing.mul_nonneg hL (by grind)
 have hFbound:∀z,Closure U z→f z-f x≤M0:=by
   intro z hz
   have hd:=cube_distance_bound A B hAB z x (hX z hz) (hX x (closure_inside U x hx))
   have hdist:distance z x≤D0+1:=(distance_le_iff _ _ _ (by grind)).mpr (by have:=sq_nonneg D0;grind)
   have h:=scalar_global_abs (Closure U) f L hL hfG z x hz (closure_inside U x hx)
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hdist hL
   unfold M0;grind
 let eps:=α*gap/(4*(M0+1))
 have hε:0<eps:=positive_div _ _ (OrderedRing.mul_pos hα hgap) (by grind)
 have hEα:0≤eps/α:=by have:=positive_div eps α hε hα;grind
 have heq:eps*(4*(M0+1))=α*gap:=by unfold eps;grind
 have hbudget:eps/α*M0≤gap/4:=by
   have hαeq:(eps/α)*(4*(M0+1))=gap:=by grind
   have h1:=OrderedRing.mul_nonneg hEα (by grind:0≤M0)
   grind
 let Good:=fun z=>U z∧α≤Lu z∧f x≤f z∧g z-f z≤g x-f x+(eps/α)*(f z-f x)
 have hGood:Good x:=⟨hx,by unfold α;grind,by grind,by grind⟩
 let P:K→Prop:=fun v=>∃z,Good z∧v=f z
 have hP:P (f x):=⟨x,hGood,rfl⟩
 have hPup:∀v,P v→v≤f x+M0:=by
   rintro v ⟨z,hz,rfl⟩
   have h:=hFbound z (closure_inside U z hz.1)
   grind
 obtain ⟨M,hM,hMmin⟩:=CompleteOrder.supremum P ⟨_,hP⟩ ⟨f x+M0,hPup⟩
 have happrox:∀k:Nat,∃z,Good z∧M-rad (K:=K) k<f z:=by
   intro k
   by_cases h:∃z,Good z∧M-rad (K:=K) k<f z
   · exact h
   · exfalso
     have hh:=hMmin (M-rad (K:=K) k) (by
       rintro v ⟨z,hz,rfl⟩
       by_cases hh:f z≤M-rad (K:=K) k
       · exact hh
       · exact False.elim (h ⟨z,hz,by grind⟩))
     have:=rad_pos (K:=K) k;grind
 let a:=fun k=>Classical.choose (happrox k)
 have ha:∀k,Good (a k)∧M-rad (K:=K) k<f (a k):=fun k=>Classical.choose_spec (happrox k)
 have haf:∀k,f (a k)≤M:=fun k=>hM _ ⟨a k,(ha k).1,rfl⟩
 have haU:∀k,U (a k):=fun k=>(ha k).1.1
 obtain ⟨y,hyC,hCluster⟩:=cluster_exists a A B hAB (fun k=>hX _ (closure_inside U _ (haU k)))
 have hy:Closure U y:=cluster_in_closure U a (fun k=>closure_inside U _ (haU k)) y hCluster
 have hsmall:=cluster_distance a y hCluster
 have hfa:f y=M:=by
   by_cases he:f y=M
   · exact he
   · let e:=if f y<M then M-f y else f y-M
     have he':0<e:=by unfold e;split <;> grind
     let r0:=e/(4*(L+1))
     have hr0:0<r0:=positive_div _ _ he' (by grind)
     obtain ⟨N,hN⟩:=rad_tiny (e/4) (by grind)
     obtain ⟨k,hk,hd⟩:=hsmall r0 hr0 N
     have hfnear:=scalar_global_abs (Closure U) f L hL hfG (a k) y (closure_inside U _ (haU k)) hy
     have hm:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:distance (a k) y≤r0) hL
     have heq:r0*(4*(L+1))=e:=by unfold r0;grind
     have hR:=rad_mono (K:=K) hk
     have hh:=(ha k).2
     have hh':=haf k
     unfold e at heq hN
     split at heq <;> grind only
 by_cases hyU:U y
 · have hyα:α≤Lu y:=by
     by_cases h:α≤Lu y
     · exact h
     · let e:=(α-Lu y)/2
       have he:0<e:=positive_div _ _ (by grind) (by grind)
       obtain ⟨r,hr,hR⟩:=hCont y hyU e he
       obtain ⟨k,_,hd⟩:=hsmall r hr 0
       have hh:=hR (a k) (haU k) ((distance_lt_sq_iff _ _ r hr).mp hd)
       have hα':=(ha k).1.2.1
       unfold Near e at hh;grind
   have hyLv:Lv y≤Lu y:=by
     obtain hh|hh:=hmax y hyU <;> unfold α at hyα <;> grind
   let c:=Lu y+eps/3
   have hc:0≤c:=by unfold c;have:=(hf y hyU).1;grind
   have hvc:Lv y<c:=by unfold c;grind
   obtain ⟨rg,hrg,hRg⟩:=scalar_local_abs U g y c hc ((hg y hyU).2.1 c hvc)
   obtain ⟨ru,hru,hRu⟩:=hOpen y hyU
   obtain ⟨rl,hrl,hRl⟩:=hCont y hyU (eps/3) (positive_div _ _ hε (by grind))
   obtain ⟨δ1,hδ1,hδg,hδu⟩:=minpos (rg/3) (ru/3) (positive_div _ _ hrg (by grind)) (positive_div _ _ hru (by grind))
   obtain ⟨δ,hδ,hδδ,hδl⟩:=minpos δ1 rl hδ1 hrl
   obtain ⟨N,hN⟩:=rad_tiny (α*δ/2) (positive_div _ _ (OrderedRing.mul_pos hα hδ) (by grind))
   obtain ⟨k,hk,hd⟩:=hsmall δ hδ N
   have hka:Good (a k):=(ha k).1
   have hBall:∀z,distSq z (a k)≤δ*δ→U z:=by
     intro z hz
     have hdist:distance z (a k)≤δ:=(distance_le_iff _ _ _ (by grind)).mpr hz
     have ht:=distance_triangle z (a k) y
     exact hRu z ((distance_lt_sq_iff z y ru hru).mp (by grind))
   obtain ⟨b,hb,hdb,hmon,hgain⟩:=hstep (a k) hka.1 (by have:=hka.2.1;grind) δ hδ hBall
   have hdist:distance b (a k)=δ:=positive_square_unique _ _ (distance_spec _ _).1 (by grind) (by rw[(distance_spec _ _).2];exact hdb)
   have htri:=distance_triangle b (a k) y
   have hdg:distSq (a k) y<rg*rg:=(distance_lt_sq_iff _ _ rg hrg).mp (by grind)
   have hdbg:distSq b y<rg*rg:=(distance_lt_sq_iff _ _ rg hrg).mp (by grind)
   have hgstep:=hRg b (a k) hb hka.1 hdbg hdg
   rw[hdist] at hgstep
   have hLa:=hRl (a k) hka.1 ((distance_lt_sq_iff _ _ rl hrl).mp (by grind))
   have hvcost:c≤Lu (a k)+eps:=by unfold Near at hLa;unfold c;grind
   have hδc:=OrderedRing.mul_le_mul_of_nonneg_right hvcost (by grind:0≤δ)
   have hgain':α*δ≤f b-f (a k):=by
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right hka.2.1 (by grind:0≤δ)
     grind
   have hΔv:g b-f b≤g (a k)-f (a k)+eps*δ:=by grind
   have hδeps:eps*δ≤(eps/α)*(f b-f (a k)):=by
     have hm:=OrderedRing.mul_le_mul_of_nonneg_left hgain' hEα
     have he:(eps/α)*(α*δ)=eps*δ:=by grind
     rw[he] at hm;exact hm
   have hbGood:Good b:=by
     refine ⟨hb,by have:=hka.2.1;grind,by have:=hka.2.2.1;have:=OrderedRing.mul_pos hα hδ;grind,?_⟩
     have hh:=hka.2.2.2
     grind only
   have hmax':f b≤M:=hM _ ⟨b,hbGood,rfl⟩
   have hRad:=rad_mono (K:=K) hk
   have hfa':=(ha k).2
   have hpos:=OrderedRing.mul_pos hα hδ
   grind
 · have hyB:Boundary U y:=⟨hy,hyU⟩
   have hEq:=hbd y hyB
   let r0:=gap/(8*(L+C+1))
   have hr0:0<r0:=positive_div _ _ hgap (by grind)
   obtain ⟨k,_,hd⟩:=hsmall r0 hr0 0
   have hfnear:=scalar_global_abs (Closure U) f L hL hfG (a k) y (closure_inside U _ (haU k)) hy
   have hgnear:=scalar_global_abs (Closure U) g C hC hgG (a k) y (closure_inside U _ (haU k)) hy
   have hF:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:distance (a k) y≤r0) hL
   have hG:=OrderedRing.mul_le_mul_of_nonneg_left (by grind:distance (a k) y≤r0) hC
   have heq:r0*(8*(L+C+1))=gap:=by unfold r0;grind
   have hLo: -(gap/4)≤g (a k)-f (a k):=by grind only
   have hGood':=(ha k).1.2.2.2
   have hRange:=hFbound (a k) (closure_inside U _ (haU k))
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hRange hEα
   have hUp:g (a k)-f (a k)≤ -(gap*3/4):=by unfold gap at *;grind only
   grind only
#print axioms SmartSlopeChains.scalar_forward_comparison
omit [CompleteOrder K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar_neg_dist {n:Nat}(f:Vec (K:=K) n→K)(x y:Vec (K:=K) n):
 distSq (scalarMap (fun z=> -f z) x) (scalarMap (fun z=> -f z) y)=distSq (scalarMap f x) (scalarMap f y):=by
 rw[scalar_distSq,scalar_distSq];grind
omit [CompleteOrder K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar_neg_global {n:Nat}(X:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→K)(L:K)(h:GlobalLip X (scalarMap f) L):
 GlobalLip X (scalarMap (fun z=> -f z)) L:=by
 intro a b ha hb;rw[scalar_neg_dist];exact h a b ha hb
omit [CompleteOrder K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar_neg_exact {n:Nat}(U:Vec (K:=K) n→Prop)(f Lf:Vec (K:=K) n→K)(h:∀x,U x→ExactLip U (scalarMap f) x (Lf x)):
 ∀x,U x→ExactLip U (scalarMap (fun z=> -f z)) x (Lf x):=by
 intro x hx
 refine ⟨(h x hx).1,?_,?_⟩
 · intro c hc
   obtain ⟨r,hr,hR⟩:=(h x hx).2.1 c hc
   refine ⟨r,hr,?_⟩
   intro a b ha hb hra hrb;rw[scalar_neg_dist];exact hR a b ha hb hra hrb
 · intro c hc hloc
   apply (h x hx).2.2 c hc
   obtain ⟨r,hr,hR⟩:=hloc
   refine ⟨r,hr,?_⟩
   intro a b ha hb hra hrb;rw[←scalar_neg_dist];exact hR a b ha hb hra hrb
theorem scalar_tight_from_two_sided_slopes {n:Nat}(U:Vec (K:=K) n→Prop)(hOpen:OpenSet U)
 (p0:Vec (K:=K) n)(hp0:U p0)
 (A B:K)(hAB:A≤B)(hX:∀z,Closure U z→Cube A B z)
 (f Lu:Vec (K:=K) n→K)(L:K)(hL:0≤L)
 (hfG:GlobalLip (Closure U) (scalarMap f) L)(hf:∀z,U z→ExactLip U (scalarMap f) z (Lu z))
 (hCont:RelativeContinuous U Lu)(hstep:SlopeStep U f Lu)(hstepNeg:SlopeStep U (fun x=> -f x) Lu):
 TightMap (Closure U) U (Boundary U) (scalarMap f) Lu:=by
 let D:=sumV (fun _:Fin n=>(B-A)*(B-A))
 have hD:0≤D:=sumV_nonneg _ (fun _=>sq_nonneg _)
 have hDist:∀x,Closure U x→distSq x p0≤D:=fun x hx=>cube_distance_bound A B hAB x p0 (hX x hx) (hX p0 (closure_inside U p0 hp0))
 apply (actual_rigidity_equiv (Closure U) U (Boundary U) (closure_inside U) hOpen (scalarMap f) Lu L hL hfG hf p0 (closure_inside U p0 hp0) D hD hDist).mpr
 intro s hs v Lv hv hmax x hx hsx
 let g:=fun z=>v z 0
 have hvg:scalarMap g=v:=by
   funext z i
   change v z 0=v z i
   have hi:i=0:=by apply Fin.ext;omega
   rw[hi]
 obtain ⟨⟨C,hC,hgG0⟩,hvbd,hvL⟩:=hv
 have hgG:GlobalLip (Closure U) (scalarMap g) C:=by rw[hvg];exact hgG0
 have hg:∀z,U z→ExactLip U (scalarMap g) z (Lv z):=by rw[hvg];exact hvL
 have hbd:∀z,Boundary U z→f z=g z:=by
   intro z hz;exact congrArg (fun x:Vec (K:=K) 1=>x 0) (hvbd z hz)
 have h1:=scalar_forward_comparison U hOpen A B hAB hX f g Lu Lv L C hL hC hfG hgG hf hg hCont hstep hbd s hs hmax x hx hsx
 have h2:=scalar_forward_comparison U hOpen A B hAB hX (fun z=> -f z) (fun z=> -g z) Lu Lv L C hL hC
   (scalar_neg_global (Closure U) f L hfG) (scalar_neg_global (Closure U) g C hgG)
   (scalar_neg_exact U f Lu hf) (scalar_neg_exact U g Lv hg) hCont hstepNeg (fun z hz=>by rw[hbd z hz]) s hs hmax x hx hsx
 rw[←hvg]
 funext i
 change f x=g x
 grind
#print axioms SmartSlopeChains.scalar_tight_from_two_sided_slopes
end Field
end SmartSlopeChains
