import R141PoissonFiniteSecondOrderStein
namespace R141ScalarStein
open Lean.Grind SmartRealCompactness SmartSupConvolution R141Wasserstein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Two-sided, local secant formulation of an ordinary derivative.
def LocalSlope (f d:K→K):Prop:=
 ∀x eps:K,0<eps→∃delta:K,0<delta∧
 (∀y,x≤y→y≤x+delta→Bound (eps*(y-x)) (f y-f x-d x*(y-x)))∧
 (∀y,y≤x→x-delta≤y→Bound (eps*(x-y)) (f x-f y-d x*(x-y)))

theorem secant_upper_with_slack (sup:SupExists (K:=K))(f d:K→K)(hd:LocalSlope f d)
 (a b M eps:K)(hab:a≤b)(he:0<eps)(hm:∀x,a≤x→x≤b→d x≤M):
 f b-f a≤(M+eps)*(b-a):=by
 classical
 let S:K→Prop:=fun x=>a≤x∧x≤b∧f x-f a≤(M+eps)*(x-a)
 have hA:S a:=⟨by grind,hab,by grind⟩
 obtain ⟨s,hs,hnear⟩:=sup S ⟨a,hA⟩ ⟨b,fun x hx=>hx.2.1⟩
 have hsa:a≤s:=hs a hA
 have hsb:s≤b:=by
   apply Classical.byContradiction
   intro hc
   have heps:0<(s-b)/2:=by grind
   obtain ⟨t,ht,hts⟩:=hnear _ heps
   have ht' :=ht.2.1;grind
 obtain ⟨delta,hdelta,hRight,hLeft⟩:=hd s eps he
 obtain ⟨t,ht,hst⟩:=hnear delta hdelta
 have hts:=hs t ht
 have hds:=hm s hsa hsb
 have hl:=hLeft t hts hst
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hds (show 0≤s-t by grind)
 have hsf:f s-f a≤(M+eps)*(s-a):=by
   have ht' :=ht.2.2
   unfold Bound at hl
   grind
 have hS:S s:=⟨hsa,hsb,hsf⟩
 by_cases heq:s=b
 · rw[heq] at hsf;exact hsf
 · have hslt:s<b:=by grind
   let q:=if s+delta≤b then s+delta else b
   have hq:s<q∧q≤b∧q≤s+delta:=by unfold q;split<;>grind
   have hr:=hRight q (by grind) hq.2.2
   have hmul':=OrderedRing.mul_le_mul_of_nonneg_right hds (show 0≤q-s by grind)
   have hQ:S q:=by
     refine ⟨by grind,hq.2.1,?_⟩
     unfold Bound at hr
     grind
   have hsq:=hs q hQ
   grind

theorem secant_upper (sup:SupExists (K:=K))(f d:K→K)(hd:LocalSlope f d)
 (a b M:K)(hab:a≤b)(hm:∀x,a≤x→x≤b→d x≤M):
 f b-f a≤M*(b-a):=by
 apply Classical.byContradiction
 intro hc
 have hg:0<f b-f a-M*(b-a):=by grind
 have hne:b-a≠0:=by grind
 have hpos:0<b-a:=by grind
 have hi:0<(b-a)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hpos
 let eps:K:=((f b-f a-M*(b-a))*(b-a)⁻¹)/2
 have hp:=OrderedRing.mul_pos hg hi
 have he:0<eps:=by unfold eps;grind
 have h:=secant_upper_with_slack sup f d hd a b M eps hab he hm
 have ee:eps*(b-a)=(f b-f a-M*(b-a))/2:=by unfold eps;grind
 grind

theorem local_slope_neg (f d:K→K)(h:LocalSlope f d):LocalSlope (fun x=> -f x) (fun x=> -d x):=by
 intro x eps he
 obtain ⟨delta,hdelta,hr,hl⟩:=h x eps he
 refine ⟨delta,hdelta,?_,?_⟩
 · intro y hxy hyd
   have hh:=hr y hxy hyd
   unfold Bound at *;grind
 · intro y hyx hyd
   have hh:=hl y hyx hyd
   unfold Bound at *;grind

theorem secant_bound (sup:SupExists (K:=K))(f d:K→K)(hd:LocalSlope f d)
 (a b M:K)(hab:a≤b)(hm:∀x,a≤x→x≤b→Bound M (d x)):
 Bound (M*(b-a)) (f b-f a):=by
 have hu:=secant_upper sup f d hd a b M hab (fun x hx hy=>(hm x hx hy).2)
 have hl:=secant_upper sup (fun x=> -f x) (fun x=> -d x) (local_slope_neg f d hd) a b M hab
   (fun x hx hy=>by have h:=hm x hx hy;unfold Bound at h;grind)
 unfold Bound;grind
end R141ScalarStein
#print axioms R141ScalarStein.secant_upper
#print axioms R141ScalarStein.secant_bound

namespace R141ScalarStein
open Lean.Grind SmartRealCompactness SmartSupConvolution R141Wasserstein R141PoissonAnalytic R141Determinant
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Integral a=∫ exp(-wt-t²/2), b=∫ t exp(-wt-t²/2), c=∫(H(sgn(x)(w+t))-H(x)) exp(-wt-t²/2).
-- The moments and integration-by-parts identities are the explicit Gaussian interface.
def GaussianTailMoments (H g J a b c:K→K):Prop:= open Classical in
 ∀x,let w:=mag x
   0≤a x∧a x≤2∧0≤b x∧w*a x+b x=1∧
   w*w*b x≤1∧Bound (b x) (c x)∧
   g x=(if 0≤x then -(a x*H x+c x) else a x*H x+c x)∧
   J x=H x+x*g x

theorem tail_stein_pointwise (H g J a b c:K→K)(hm:GaussianTailMoments H g J a b c)
 (hH:∀x,Bound (mag x+1) (H x)) (x:K):
 Bound 3 (g x)∧Bound 5 (J x)∧Bound 5 (x*J x):=by
 classical
 let w:=mag x
 obtain ⟨ha,ha2,hb,hid,hwb,hc,hg,hJ⟩:=hm x
 change w*a x+b x=1 at hid
 change w*w*b x≤1 at hwb
 have hw:0≤w:=mag_nonneg x
 have hmH:Bound (w+1) (H x):=hH x
 have hA:Bound (a x) (a x):=by unfold Bound;grind
 have hmul:Bound (a x*(w+1)) (a x*H x):=bounded_mul _ _ _ _ hA hmH
 have hadd:=bound_add _ _ _ _ hmul hc
 have hsmall:Bound 3 (a x*H x+c x):=bound_relax _ _ _ hadd (by grind)
 have hG:Bound 3 (g x):=by
   rw[hg];split <;> (unfold Bound at *;grind)
 have hXG:x*g x= -(w*(a x*H x+c x)):=by
   rw[hg];unfold w mag;by_cases hx:0≤x
   · simp only [if_pos hx];grind
   · simp only [if_neg hx];grind
 have hJ':J x=b x*H x-w*c x:=by rw[hJ,hXG];grind
 have hJb:Bound (b x*(2*w+1)) (J x):=by
   have hbB:Bound (b x) (b x):=by unfold Bound;grind
   have hwB:Bound w w:=by unfold Bound;grind
   have h1:Bound (b x*(w+1)) (b x*H x):=bounded_mul _ _ _ _ hbB hmH
   have h2:Bound (w*b x) (w*c x):=bounded_mul _ _ _ _ hwB hc
   rw[hJ']
   have h:=bound_sub _ _ _ _ h1 h2
   have e:b x*(w+1)+w*b x=b x*(2*w+1):=by grind
   rwa[e] at h
 by_cases hw1:w≤1
 · have hxB:Bound w x:=mag_bound x
   have hX:Bound 1 x:=bound_relax _ _ _ hxB hw1
   have hHG:Bound 2 (H x):=bound_relax _ _ _ hmH (by grind)
   have hxg:Bound (1*3) (x*g x):=bounded_mul _ _ _ _ hX hG
   have hJ5:Bound 5 (J x):=by rw[hJ];exact bound_relax _ _ _ (bound_add _ _ _ _ hHG hxg) (by grind)
   have hxj:Bound (1*5) (x*J x):=bounded_mul _ _ _ _ hX hJ5
   exact ⟨hG,hJ5,bound_relax _ _ _ hxj (by grind)⟩
 · have hwgt:1≤w:=by grind
   have hmul1:=OrderedRing.mul_le_mul_of_nonneg_right hwgt hb
   have hmul2:=OrderedRing.mul_le_mul_of_nonneg_left hmul1 hw
   have hwb1:w*b x≤1:=by grind
   have hb1:b x≤1:=by grind
   have hJ3:Bound 3 (J x):=bound_relax _ _ _ hJb (by grind)
   have hxB:Bound w x:=mag_bound x
   have hxjb:Bound (w*(b x*(2*w+1))) (x*J x):=bounded_mul _ _ _ _ hxB hJb
   have hxj:Bound 3 (x*J x):=bound_relax _ _ _ hxjb (by grind)
   exact ⟨hG,bound_relax _ _ _ hJ3 (by grind),bound_relax _ _ _ hxj (by grind)⟩

theorem scalar_lipschitz_from_slope (sup:SupExists (K:=K))(g J:K→K)(hd:LocalSlope g J)(M:K)
 (hM:∀x,Bound M (J x))(a b:K):
 Bound (M*mag (b-a)) (g b-g a):=by
 by_cases h:a≤b
 · have h1:=secant_bound sup g J hd a b M h (fun x _ _=>hM x)
   have e:mag (b-a)=b-a:=by unfold mag;rw[if_pos (by grind)]
   rwa[e]
 · have h1:=secant_bound sup g J hd b a M (by grind) (fun x _ _=>hM x)
   have e:mag (b-a)=a-b:=by unfold mag;rw[if_neg (by grind)];grind
   rw[e];unfold Bound at *;grind

theorem local_slope_times_coordinate (g J:K→K)(hd:LocalSlope g J)(hJ:∀x,Bound 5 (J x)):
 LocalSlope (fun x=>x*g x) (fun x=>g x+x*J x):=by
 classical
 intro x eps he
 let A:=mag x+1
 have hA:0<A:=by have h:=mag_nonneg x;unfold A;grind
 let e:=eps*(2*A)⁻¹
 have he0:0<e:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 obtain ⟨d,hd0,hr,hl⟩:=hd x e he0
 let d1:=if d≤1 then d else 1
 let d2:=if d1≤eps/10 then d1 else eps/10
 have hd1:0<d1∧d1≤d∧d1≤1:=by unfold d1;split<;>grind
 have hd2:0<d2∧d2≤d1∧d2≤eps/10:=by unfold d2;split<;>grind
 have hd2d:d2≤d:=by grind
 have hd21:d2≤1:=by grind
 have hne:2*A≠0:=by grind
 have heA:A*e=eps/2:=by unfold e;grind
 have hx:=mag_bound x
 have hj:=hJ x
 refine ⟨d2,hd2.1,?_,?_⟩
 · intro y hxy hy
   have hdist:0≤y-x:=by grind
   have hdist1:y-x≤1:=by grind
   have hdist2:y-x≤eps/10:=by grind
   have hyB:Bound A y:=by unfold Bound at *;unfold A;grind
   have hR:=hr y hxy (by grind)
   have h1:Bound (A*(e*(y-x))) (y*(g y-g x-J x*(y-x))):=bounded_mul _ _ _ _ hyB hR
   have h2:Bound (5*(y-x)) (J x*(y-x)):=bounded_mul _ _ _ _ hj (by unfold bounded;grind)
   have h3:Bound (5*(y-x)*(y-x)) (J x*(y-x)*(y-x)):=bounded_mul _ _ _ _ h2 (by unfold bounded;grind)
   have hs:=bound_add _ _ _ _ h1 h3
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right hdist2 hdist
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left hm (show 0≤(5:K) by grind)
   have eq1:A*(e*(y-x))=(A*e)*(y-x):=by grind
   have hz:A*(e*(y-x))+5*(y-x)*(y-x)≤eps*(y-x):=by rw[eq1,heA];grind
   exact bound_relax _ _ _ (by
     have hEq:y*(g y-g x-J x*(y-x))+J x*(y-x)*(y-x)=y*g y-x*g x-(g x+x*J x)*(y-x):=by grind
     rwa[hEq] at hs) hz
 · intro y hyx hy
   have hdist:0≤x-y:=by grind
   have hdist1:x-y≤1:=by grind
   have hdist2:x-y≤eps/10:=by grind
   have hyB:Bound A y:=by unfold Bound at *;unfold A;grind
   have hR:=hl y hyx (by grind)
   have h1:Bound (A*(e*(x-y))) (y*(g x-g y-J x*(x-y))):=bounded_mul _ _ _ _ hyB hR
   have h2:Bound (5*(x-y)) (J x*(x-y)):=bounded_mul _ _ _ _ hj (by unfold bounded;grind)
   have h3:Bound (5*(x-y)*(x-y)) (J x*(x-y)*(x-y)):=bounded_mul _ _ _ _ h2 (by unfold bounded;grind)
   have hs:=bound_sub _ _ _ _ h1 h3
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right hdist2 hdist
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left hm (show 0≤(5:K) by grind)
   have eq1:A*(e*(x-y))=(A*e)*(x-y):=by grind
   have hz:A*(e*(x-y))+5*(x-y)*(x-y)≤eps*(x-y):=by rw[eq1,heA];grind
   exact bound_relax _ _ _ (by
     have hEq:y*(g x-g y-J x*(x-y))-J x*(x-y)*(x-y)=x*g x-y*g y-(g x+x*J x)*(x-y):=by grind
     rwa[hEq] at hs) hz
end R141ScalarStein
#print axioms R141ScalarStein.tail_stein_pointwise
#print axioms R141ScalarStein.local_slope_times_coordinate

namespace R141ScalarStein
open Lean.Grind SmartRealCompactness SmartSupConvolution R141Wasserstein R141PoissonAnalytic R141Determinant
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem local_slope_sub_linear (g J:K→K)(hd:LocalSlope g J)(c:K):
 LocalSlope (fun x=>g x-c*x) (fun x=>J x-c):=by
 intro x eps he
 obtain ⟨delta,hdelta,hr,hl⟩:=hd x eps he
 refine ⟨delta,hdelta,?_,?_⟩
 · intro y hxy hyd
   have h:=hr y hxy hyd
   have hEq:g y-c*y-(g x-c*x)-(J x-c)*(y-x)=g y-g x-J x*(y-x):=by grind
   simpa only [hEq] using h
 · intro y hyx hyd
   have h:=hl y hyx hyd
   have hEq:g x-c*x-(g y-c*y)-(J x-c)*(x-y)=g x-g y-J x*(x-y):=by grind
   simpa only [hEq] using h

theorem bounded_stein_taylor (sup:SupExists (K:=K))(H g J a b c:K→K)
 (hm:GaussianTailMoments H g J a b c)(hH:∀x,Bound (mag x+1) (H x))
 (hLip:∀x y,Bound (mag (y-x)) (H y-H x))(hd:LocalSlope g J):
 (∀x,Bound 3 (g x))∧(∀x,Bound 5 (J x))∧
 (∀x y,Bound (9*mag (y-x)) (J y-J x))∧
 (∀x y,Bound (10*mag (y-x)) (g y-g x-J x*(y-x))∧
         Bound (9*((y-x)*(y-x))) (g y-g x-J x*(y-x))):=by
 have hG:∀x,Bound 3 (g x):=fun x=>(tail_stein_pointwise H g J a b c hm hH x).1
 have hJ:∀x,Bound 5 (J x):=fun x=>(tail_stein_pointwise H g J a b c hm hH x).2.1
 have hXJ:∀x,Bound 5 (x*J x):=fun x=>(tail_stein_pointwise H g J a b c hm hH x).2.2
 have hXDer:=local_slope_times_coordinate g J hd hJ
 have hXD:∀x,Bound 8 (g x+x*J x):=fun x=>bound_relax _ _ _ (bound_add _ _ _ _ (hG x) (hXJ x)) (by grind)
 have hJl:∀x y,Bound (9*mag (y-x)) (J y-J x):=by
   intro x y
   have h1:=scalar_lipschitz_from_slope sup _ _ hXDer 8 hXD x y
   have h2:=hLip x y
   have h:=bound_add _ _ _ _ h1 h2
   have hEq:(y*g y-x*g x)+(H y-H x)=J y-J x:=by
     have hx:=(hm x).2.2.2.2.2.2.2
     have hy:=(hm y).2.2.2.2.2.2.2
     grind
   rw[hEq] at h
   exact bound_relax _ _ _ h (by grind)
 refine ⟨hG,hJ,hJl,?_⟩
 intro x y
 have h1:=scalar_lipschitz_from_slope sup g J hd 5 hJ x y
 have h2:Bound (5*mag (y-x)) (J x*(y-x)):=bounded_mul _ _ _ _ (hJ x) (mag_bound _)
 have h3:=bound_relax _ _ _ (bound_sub _ _ _ _ h1 h2) (show 5*mag (y-x)+5*mag (y-x)≤10*mag (y-x) by grind)
 refine ⟨h3,?_⟩
 let f:K→K:=fun t=>g t-J x*t
 let D:K→K:=fun t=>J t-J x
 have hf:LocalSlope f D:=local_slope_sub_linear g J hd (J x)
 by_cases hxy:x≤y
 · have e:mag (y-x)=y-x:=by unfold mag;rw[if_pos (by grind)]
   have hB:∀t,x≤t→t≤y→Bound (9*(y-x)) (D t):=by
     intro t hxt hty
     have ht:=hJl x t
     have e':mag (t-x)=t-x:=by unfold mag;rw[if_pos (by grind)]
     rw[e'] at ht
     exact bound_relax _ _ _ ht (by grind)
   have hh:=secant_bound sup f D hf x y (9*(y-x)) hxy hB
   unfold f at hh
   unfold Bound at *;grind
 · have e:mag (y-x)=x-y:=by unfold mag;rw[if_neg (by grind)];grind
   have hB:∀t,y≤t→t≤x→Bound (9*(x-y)) (D t):=by
     intro t hyt htx
     have ht:=hJl t x
     have e':mag (x-t)=x-t:=by unfold mag;rw[if_pos (by grind)]
     rw[e'] at ht
     unfold D Bound at *;grind
   have hh:=secant_bound sup f D hf y x (9*(x-y)) (by grind) hB
   unfold f at hh
   unfold Bound at *;grind

theorem bound_square (M x:K)(h:Bound M x):x*x≤M*M:=by
 have hh:bounded (M*M) (x*x):=bounded_mul _ _ _ _ h h
 exact hh.2

theorem scalar_stein_squared_remainders (sup:SupExists (K:=K))(H g J a b c:K→K)
 (hm:GaussianTailMoments H g J a b c)(hH:∀x,Bound (mag x+1) (H x))
 (hLip:∀x y,Bound (mag (y-x)) (H y-H x))(hd:LocalSlope g J):
 (∀x,Bound 10 (g x))∧(∀x,Bound 10 (J x))∧
 (∀x y,let r:=g y-g x-J x*(y-x);let d:=y-x
   r*r≤(10*10)*(d*d)∧r*r≤(10*10)*((d*d)*(d*d))):=by
 obtain ⟨hG,hJ,_,hR⟩:=bounded_stein_taylor sup H g J a b c hm hH hLip hd
 refine ⟨fun x=>bound_relax _ _ _ (hG x) (by grind),fun x=>bound_relax _ _ _ (hJ x) (by grind),?_⟩
 intro x y
 dsimp only
 obtain ⟨h1,h2⟩:=hR x y
 have hr1:=bound_square _ _ h1
 have hm2:=mag_sq (y-x)
 have hr2:=bound_square _ _ h2
 have hD:0≤(y-x)*(y-x):=by rw[←hm2];exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
 have hDD:=OrderedRing.mul_nonneg hD hD
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right (show (81:K)≤100 by grind) hDD
 constructor <;> grind
end R141ScalarStein
#print axioms R141ScalarStein.bounded_stein_taylor
#print axioms R141ScalarStein.scalar_stein_squared_remainders

