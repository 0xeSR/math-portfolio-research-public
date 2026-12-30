
import R141GaussianIntegral
namespace R141GaussianSteinSolution
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential R141ScalarCalculus R141GaussianIntegral
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def rho (sup:SupExists (K:=K))(x:K):K:=kernel sup 0 x
noncomputable def normalMean (sup:SupExists (K:=K))(P:TailIntegral K)(h:K→K):K:=
 (P.I (fun t=>h t*rho sup t)+P.I (fun t=>h (-t)*rho sup t))*(2*P.I (rho sup))⁻¹
theorem bound_integral (P:TailIntegral K)(f B:K→K)(hf:P.valid f)(hB:P.valid B)
 (h:∀t,0≤t→Bound (B t) (f t)):Bound (P.I B) (P.I f):=by
 have hU:=P.monotone f B hf hB (fun t ht=>(h t ht).2)
 have hL:=P.monotone (fun t=> (-1:K)*B t) f (P.scale (-1) _ hB) hf (fun t ht=>by have hh:=(h t ht).1;grind)
 rw[P.linear_scale _ _ hB] at hL
 unfold Bound;grind
theorem normal_mean_centered_bound (sup:SupExists (K:=K))(P:TailIntegral K)(h:K→K)
 (hk:P.valid (rho sup))(htk:P.valid (fun t=>t*rho sup t))(httk:P.valid (fun t=>t*t*rho sup t))
 (hhp:P.valid (fun t=>h t*rho sup t))(hhm:P.valid (fun t=>h (-t)*rho sup t))
 (hLip:∀x y,Bound (mag (y-x)) (h y-h x)):
 (∀x,Bound (mag x+1) (h x-normalMean sup P h))∧
 P.I (fun t=>(h t-normalMean sup P h)*rho sup t)+
 P.I (fun t=>(h (-t)-normalMean sup P h)*rho sup t)=0:=by
 let a:=P.I (rho sup)
 let n:=normalMean sup P h
 have bm:=gaussian_base_moments sup P hk htk httk
 have ha:1≤a:=bm.2.2.1
 have hb:P.I (fun t=>t*rho sup t)=1:=bm.1
 have hne:2*a≠0:=by grind
 have hFormula:n*(2*a)=P.I (fun t=>h t*rho sup t)+P.I (fun t=>h (-t)*rho sup t):=by unfold n normalMean a;grind
 have hC:∀x,Bound (mag x+1) (h x-n):=by
   intro x
   let B:=fun t=>(mag x+t)*rho sup t
   have hB:P.valid B:=by
     have e:B=(fun t=>mag x*rho sup t+t*rho sup t):=by funext t;unfold B;grind
     rw[e];exact P.add _ _ (P.scale _ _ hk) htk
   have hBI:P.I B=mag x*a+1:=by
     have e:B=(fun t=>mag x*rho sup t+t*rho sup t):=by funext t;unfold B;grind
     rw[e,P.linear_add _ _ (P.scale _ _ hk) htk,P.linear_scale _ _ hk,hb]
   have hp:P.valid (fun t=>(h x-h t)*rho sup t):=by
     have e:(fun t=>(h x-h t)*rho sup t)=(fun t=>h x*rho sup t+(-1:K)*(h t*rho sup t)):=by funext t;grind
     rw[e];exact P.add _ _ (P.scale _ _ hk) (P.scale _ _ hhp)
   have hm:P.valid (fun t=>(h x-h (-t))*rho sup t):=by
     have e:(fun t=>(h x-h (-t))*rho sup t)=(fun t=>h x*rho sup t+(-1:K)*(h (-t)*rho sup t)):=by funext t;grind
     rw[e];exact P.add _ _ (P.scale _ _ hk) (P.scale _ _ hhm)
   have hP:=bound_integral P _ B hp hB (by
     intro t ht
     have hX:=mag_bound x
     have hd:mag (x-t)≤mag x+t:=by unfold mag at ⊢;split<;> (unfold Bound at hX;grind)
     have hH:=bound_relax _ _ _ (hLip t x) hd
     have hr:0≤rho sup t:=by have h:=kernel_positive sup 0 t;exact Std.le_of_lt h
     have hR:Bound (rho sup t) (rho sup t):=by unfold Bound;grind
     exact bounded_mul _ _ _ _ hH hR)
   have hM:=bound_integral P _ B hm hB (by
     intro t ht
     have hX:=mag_bound x
     have hd:mag (x-(-t))≤mag x+t:=by unfold mag at ⊢;split<;> (unfold Bound at hX;grind)
     have hH:=bound_relax _ _ _ (hLip (-t) x) hd
     have hr:0≤rho sup t:=by have h:=kernel_positive sup 0 t;exact Std.le_of_lt h
     have hR:Bound (rho sup t) (rho sup t):=by unfold Bound;grind
     exact bounded_mul _ _ _ _ hH hR)
   have eP:(fun t=>(h x-h t)*rho sup t)=(fun t=>h x*rho sup t+(-1:K)*(h t*rho sup t)):=by funext t;grind
   have eM:(fun t=>(h x-h (-t))*rho sup t)=(fun t=>h x*rho sup t+(-1:K)*(h (-t)*rho sup t)):=by funext t;grind
   rw[eP,P.linear_add _ _ (P.scale _ _ hk) (P.scale _ _ hhp),P.linear_scale _ _ hk,P.linear_scale _ _ hhp,hBI] at hP
   rw[eM,P.linear_add _ _ (P.scale _ _ hk) (P.scale _ _ hhm),P.linear_scale _ _ hk,P.linear_scale _ _ hhm,hBI] at hM
   have hS:=bound_add _ _ _ _ hP hM
   have e:(h x*P.I (rho sup)+(-1:K)*P.I (fun t=>h t*rho sup t))+
       (h x*P.I (rho sup)+(-1:K)*P.I (fun t=>h (-t)*rho sup t))=(2*a)*(h x-n):=by
     change (h x*a+(-1:K)*P.I (fun t=>h t*rho sup t))+
       (h x*a+(-1:K)*P.I (fun t=>h (-t)*rho sup t))=(2*a)*(h x-n)
     grind
   rw[e] at hS
   have hSr:Bound ((2*a)*(mag x+1)) ((2*a)*(h x-n)):=bound_relax _ _ _ hS (by unfold a at *;grind)
   have hp:0<2*a:=by grind
   unfold Bound at *
   have h1:-(mag x+1)≤h x-n:=by
     by_cases hh:-(mag x+1)≤h x-n
     · exact hh
     · have hm:=OrderedRing.mul_lt_mul_of_pos_left (show h x-n< -(mag x+1) by grind) hp
       grind
   have h2:h x-n≤mag x+1:=by
     by_cases hh:h x-n≤mag x+1
     · exact hh
     · have hm:=OrderedRing.mul_lt_mul_of_pos_left (show mag x+1<h x-n by grind) hp
       grind
   exact ⟨h1,h2⟩
 have eP:(fun t=>(h t-n)*rho sup t)=(fun t=>h t*rho sup t+(-n)*rho sup t):=by funext t;grind
 have eM:(fun t=>(h (-t)-n)*rho sup t)=(fun t=>h (-t)*rho sup t+(-n)*rho sup t):=by funext t;grind
 refine ⟨hC,?_⟩
 change P.I (fun t=>(h t-n)*rho sup t)+P.I (fun t=>(h (-t)-n)*rho sup t)=0
 rw[eP,eM,P.linear_add _ _ hhp (P.scale _ _ hk),P.linear_add _ _ hhm (P.scale _ _ hk),P.linear_scale _ _ hk]
 change P.I (fun t=>h t*rho sup t)+(-n)*a+(P.I (fun t=>h (-t)*rho sup t)+(-n)*a)=0
 grind
end R141GaussianSteinSolution
#print axioms R141GaussianSteinSolution.normal_mean_centered_bound

namespace R141GaussianSteinSolution
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential R141ScalarCalculus R141GaussianIntegral
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Continuous (f:K→K):Prop:=∀x eps,0<eps→∃delta,0<delta∧∀y,mag (y-x)≤delta→Bound eps (f y-f x)
theorem rho_global_bound (sup:SupExists (K:=K))(x:K):Bound 1 (rho sup x):=by
 have hp:=exp_positive sup (-(0*x+x*x/2))
 have h:=exp_monotone sup (-(0*x+x*x/2)) 0 (by
   have hs:0≤x*x:=by rw[←mag_sq];exact OrderedRing.mul_nonneg (mag_nonneg x) (mag_nonneg x)
   grind)
 rw[exp_zero] at h
 unfold rho kernel Bound
 grind
theorem continuous_weighted_lipschitz (sup:SupExists (K:=K))(H:K→K)
 (hLip:∀x y,Bound (mag (y-x)) (H y-H x)):
 Continuous (fun x=>H x*rho sup x):=by
 classical
 intro x eps he
 obtain ⟨d0,hd0,hR⟩:=first_order_bound (rho sup) (fun t=> -(0+t)*rho sup t) (kernel_derivative sup 0) x
 let A:=mag (-(0+x)*rho sup x)+1
 let C:=1+mag (H x)*A
 have hA:0<A:=by unfold A;have h:=mag_nonneg (-(0+x)*rho sup x);grind
 have hM:0≤mag (H x)*A:=OrderedRing.mul_nonneg (mag_nonneg _) (by grind)
 have hC:0<C:=by unfold C;grind
 let d1:=eps*C⁻¹
 have hd1:0<d1:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hC)
 let d:=if d0≤d1 then d0 else d1
 have hd:0<d∧d≤d0∧d≤d1:=by unfold d;split<;>grind
 have hcne:C≠0:=by grind
 have hed:C*d1=eps:=by unfold d1;grind
 refine ⟨d,hd.1,?_⟩
 intro y hy
 let t:=mag (y-x)
 have ht:0≤t:=mag_nonneg _
 have h1:Bound t (H y-H x):=hLip x y
 have hr:=hR y (by unfold t at *;grind)
 have hB1:Bound (t*1) ((H y-H x)*rho sup y):=bounded_mul _ _ _ _ h1 (rho_global_bound sup y)
 have hB2:Bound (mag (H x)*(A*t)) (H x*(rho sup y-rho sup x)):=bounded_mul _ _ _ _ (mag_bound _) hr
 have hh:=bound_add _ _ _ _ hB1 hB2
 have e:(H y-H x)*rho sup y+H x*(rho sup y-rho sup x)=H y*rho sup y-H x*rho sup x:=by grind
 rw[e] at hh
 have heq:t*1+mag (H x)*(A*t)=C*t:=by unfold C;grind
 rw[heq] at hh
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (show t≤d1 by unfold t;grind) (show 0≤C by grind)
 rw[hed] at hM
 exact bound_relax _ _ _ hh hM

-- Exact generic integral translation and finite-interval order bounds.
structure TailPieces (P:TailIntegral K)(f:K→K) where
 segment:K→K→K
 right:∀x y,0≤x→x≤y→P.I (fun t=>f (x+t))-P.I (fun t=>f (y+t))=segment x y
 left:∀x y,x≤y→y≤0→P.I (fun t=>f (y-t))-P.I (fun t=>f (x-t))=segment x y
 join:∀x y z,x≤y→y≤z→segment x y+segment y z=segment x z
 bounds:∀x y l u,x≤y→(∀t,x≤t→t≤y→l≤f t∧f t≤u)→l*(y-x)≤segment x y∧segment x y≤u*(y-x)
 right_valid:∀x,0≤x→P.valid (fun t=>f (x+t))
 left_valid:∀x,x≤0→P.valid (fun t=>f (x-t))

noncomputable def tailPrimitive (P:TailIntegral K)(f:K→K)(x:K):K:=open Classical in
 if 0≤x then -P.I (fun t=>f (x+t)) else P.I (fun t=>f (x-t))
theorem primitive_right (P:TailIntegral K)(f:K→K)(x:K)(hx:0≤x):
 tailPrimitive P f x= -P.I (fun t=>f (x+t)):=by unfold tailPrimitive;rw[if_pos hx]
theorem primitive_left (P:TailIntegral K)(f:K→K)(h0:P.I f+P.I (fun t=>f (-t))=0)(x:K)(hx:x≤0):
 tailPrimitive P f x=P.I (fun t=>f (x-t)):=by
 by_cases hp:0≤x
 · have e:x=0:=by grind
   subst x
   rw[primitive_right P f 0 (by grind)]
   have e1:(fun t=>f (0+t))=f:=by funext t;congr 1;grind
   have e2:(fun t=>f (0-t))=(fun t=>f (-t)):=by funext t;congr 1;grind
   rw[e1,e2];grind
 · unfold tailPrimitive;rw[if_neg hp]
theorem primitive_difference (P:TailIntegral K)(f:K→K)(Q:TailPieces P f)
 (h0:P.I f+P.I (fun t=>f (-t))=0)(x y:K)(hxy:x≤y):
 tailPrimitive P f y-tailPrimitive P f x=Q.segment x y:=by
 by_cases hx:0≤x
 · rw[primitive_right P f x hx,primitive_right P f y (by grind)]
   have h:=Q.right x y hx hxy;grind
 · by_cases hy:y≤0
   · rw[primitive_left P f h0 x (by grind),primitive_left P f h0 y hy]
     exact Q.left x y hxy hy
   · have h1:tailPrimitive P f 0-tailPrimitive P f x=Q.segment x 0:=by
       rw[primitive_left P f h0 x (by grind),primitive_left P f h0 0 (by grind)]
       exact Q.left x 0 (by grind) (by grind)
     have h2:tailPrimitive P f y-tailPrimitive P f 0=Q.segment 0 y:=by
       rw[primitive_right P f 0 (by grind),primitive_right P f y (by grind)]
       have h:=Q.right 0 y (by grind) (by grind);grind
     have h3:=Q.join x 0 y (by grind) (by grind)
     grind
theorem primitive_derivative (P:TailIntegral K)(f:K→K)(Q:TailPieces P f)
 (h0:P.I f+P.I (fun t=>f (-t))=0)(hc:Continuous f):
 Derivative (tailPrimitive P f) f:=by
 intro x eps he
 obtain ⟨d,hd,hc⟩:=hc x eps he
 refine ⟨d,hd,?_⟩
 intro y hy
 by_cases hxy:x≤y
 · have e:mag (y-x)=y-x:=by unfold mag;rw[if_pos (by grind)]
   rw[e] at hy ⊢
   have hBounds:=Q.bounds x y (f x-eps) (f x+eps) hxy (by
     intro t hxt hty
     have e':mag (t-x)=t-x:=by unfold mag;rw[if_pos (by grind)]
     have h:=hc t (by rw[e'];grind)
     unfold Bound at h;grind)
   rw[primitive_difference P f Q h0 x y hxy]
   unfold Bound;grind
 · have e:mag (y-x)=x-y:=by unfold mag;rw[if_neg (by grind)];grind
   rw[e] at hy ⊢
   have hBounds:=Q.bounds y x (f x-eps) (f x+eps) (by grind) (by
     intro t hyt htx
     have e':mag (t-x)=x-t:=by unfold mag;split<;>grind
     have h:=hc t (by rw[e'];grind)
     unfold Bound at h;grind)
   have h:=primitive_difference P f Q h0 y x (by grind)
   unfold Bound;grind
end R141GaussianSteinSolution
#print axioms R141GaussianSteinSolution.continuous_weighted_lipschitz
#print axioms R141GaussianSteinSolution.primitive_derivative

namespace R141GaussianSteinSolution
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential R141ScalarCalculus R141GaussianIntegral
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def oriented (x t:K):K:=open Classical in if 0≤x then x+t else x-t
noncomputable def inverseRho (sup:SupExists (K:=K))(x:K):K:=expReal sup (x*x/2)
noncomputable def steinG (sup:SupExists (K:=K))(P:TailIntegral K)(H:K→K)(x:K):K:=
 inverseRho sup x*tailPrimitive P (fun t=>H t*rho sup t) x
noncomputable def steinJ (sup:SupExists (K:=K))(P:TailIntegral K)(H:K→K)(x:K):K:=H x+x*steinG sup P H x
theorem rho_inverse (sup:SupExists (K:=K))(x:K):inverseRho sup x*rho sup x=1:=by
 unfold inverseRho rho kernel
 have e: -(0*x+x*x/2)= -(x*x/2):=by grind
 rw[e,exp_neg]
 have h:=exp_positive sup (x*x/2)
 grind
theorem inverse_rho_derivative (sup:SupExists (K:=K)):
 Derivative (inverseRho sup) (fun x=>x*inverseRho sup x):=by
 have hn:=derivative_quadratic (0:K)
 have h:=derivative_mul _ _ _ _ (derivative_constant (-1:K)) hn
 have e1:(fun x=> (-1:K)*(-(0*x+x*x/2)))=(fun x=>x*x/2):=by funext x;grind
 have e2:(fun x=>(0:K)*(-(0*x+x*x/2))+(-1:K)*(-(0+x)))=(fun x=>x):=by funext x;grind
 rw[e1,e2] at h
 have hh:=derivative_chain _ _ (expReal sup) (expReal sup) h (derivative_exp sup)
 have e3:(fun x=>expReal sup (x*x/2)*x)=(fun x=>x*inverseRho sup x):=by funext x;unfold inverseRho;grind
 rw[e3] at hh
 exact hh
theorem rho_shift (sup:SupExists (K:=K))(x t:K):
 rho sup (oriented x t)=rho sup x*kernel sup (mag x) t:=by
 unfold rho kernel oriented mag
 by_cases h:0≤x
 · rw[if_pos h,if_pos h,←exp_add]
   congr 1;grind
 · rw[if_neg h,if_neg h,←exp_add]
   congr 1;grind
theorem oriented_distance (x t:K)(ht:0≤t):mag (oriented x t-x)=t:=by
 unfold oriented mag
 by_cases h:0≤x
 · rw[if_pos h]
   split<;>grind
 · rw[if_neg h]
   split<;>grind

theorem stein_g_derivative (sup:SupExists (K:=K))(P:TailIntegral K)(H:K→K)
 (Q:TailPieces P (fun t=>H t*rho sup t))
 (h0:P.I (fun t=>H t*rho sup t)+P.I (fun t=>H (-t)*rho sup (-t))=0)
 (hLip:∀x y,Bound (mag (y-x)) (H y-H x)):
 LocalSlope (steinG sup P H) (steinJ sup P H):=by
 let f:=fun t=>H t*rho sup t
 have hf:=primitive_derivative P f Q h0 (continuous_weighted_lipschitz sup H hLip)
 have hh:=derivative_mul _ _ _ _ (inverse_rho_derivative sup) hf
 have e:(fun x=>(x*inverseRho sup x)*tailPrimitive P f x+inverseRho sup x*f x)=(steinJ sup P H):=by
   funext x
   have hi:=rho_inverse sup x
   unfold steinJ steinG f
   grind
 rw[e] at hh
 exact local_of_derivative _ _ hh

noncomputable def tailA (sup:SupExists (K:=K))(P:TailIntegral K)(x:K):K:=P.I (kernel sup (mag x))
noncomputable def tailB (sup:SupExists (K:=K))(P:TailIntegral K)(x:K):K:=P.I (fun t=>t*kernel sup (mag x) t)
noncomputable def tailC (sup:SupExists (K:=K))(P:TailIntegral K)(H:K→K)(x:K):K:=
 P.I (fun t=>(H (oriented x t)-H x)*kernel sup (mag x) t)
theorem stein_g_moments (sup:SupExists (K:=K))(P:TailIntegral K)(H:K→K)
 (hk:∀w,0≤w→P.valid (kernel sup w))
 (htk:∀w,0≤w→P.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→P.valid (fun t=>t*linearKernel sup w t))
 (hv:∀x,P.valid (fun t=>H (oriented x t)*kernel sup (mag x) t))
 (hLip:∀x y,Bound (mag (y-x)) (H y-H x)):
 GaussianTailMoments H (steinG sup P H) (steinJ sup P H) (tailA sup P) (tailB sup P) (tailC sup P H):=by
 classical
 intro x
 let w:=mag x
 let k:=kernel sup w
 let i:=fun t=>H (oriented x t)*k t
 let c:=fun t=>(H (oriented x t)-H x)*k t
 have hw:0≤w:=mag_nonneg x
 have hk':P.valid k:=hk w hw
 have ht':P.valid (fun t=>t*k t):=htk w hw
 have hI:P.valid i:=hv x
 have hE:c=(fun t=>i t+(-H x)*k t):=by funext t;unfold c i;grind
 have hC:P.valid c:=by rw[hE];exact P.add _ _ hI (P.scale _ _ hk')
 have hCI:P.I c=P.I i-H x*P.I k:=by
   rw[hE,P.linear_add _ _ hI (P.scale _ _ hk'),P.linear_scale _ _ hk'];grind
 have hm:=gaussian_tail_first_moments sup P w hw hk' ht' (hl w)
 have hCB:Bound (P.I (fun t=>t*k t)) (P.I c):=bound_integral P _ _ hC ht' (by
   intro t ht
   have hH:=hLip x (oriented x t)
   rw[oriented_distance x t ht] at hH
   have hPos:0≤k t:=by unfold k;have h:=kernel_positive sup w t;grind
   have hkB:Bound (k t) (k t):=by unfold Bound;grind
   exact bounded_mul _ _ _ _ hH hkB)
 have hEq:(fun t=>H (oriented x t)*rho sup (oriented x t))=(fun t=>rho sup x*i t):=by
   funext t;rw[rho_shift];unfold i k w;grind
 have hIE:P.I (fun t=>H (oriented x t)*rho sup (oriented x t))=rho sup x*P.I i:=by
   rw[hEq,P.linear_scale _ _ hI]
 have hg:steinG sup P H x=(if 0≤x then -(tailA sup P x*H x+tailC sup P H x) else tailA sup P x*H x+tailC sup P H x):=by
   have hi:=rho_inverse sup x
   by_cases hx:0≤x
   · rw[if_pos hx]
     unfold steinG tailA tailC
     rw[primitive_right _ _ _ hx]
     have e:(fun t=>H (oriented x t)*rho sup (oriented x t))=(fun t=>H (x+t)*rho sup (x+t)):=by
       funext t;unfold oriented;rw[if_pos hx]
     rw[←e,hIE]
     change inverseRho sup x* -(rho sup x*P.I i)= -(P.I k*H x+P.I c)
     grind
   · rw[if_neg hx]
     unfold steinG tailA tailC tailPrimitive
     rw[if_neg hx]
     have e:(fun t=>H (oriented x t)*rho sup (oriented x t))=(fun t=>H (x-t)*rho sup (x-t)):=by
       funext t;unfold oriented;rw[if_neg hx]
     rw[←e,hIE]
     change inverseRho sup x*(rho sup x*P.I i)=P.I k*H x+P.I c
     grind
 exact ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2,hCB,hg,rfl⟩
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rho_even (sup:SupExists (K:=K))(x:K):rho sup (-x)=rho sup x:=by
 unfold rho kernel;congr 1;grind
end R141GaussianSteinSolution
#print axioms R141GaussianSteinSolution.stein_g_derivative
#print axioms R141GaussianSteinSolution.stein_g_moments

namespace R141GaussianSteinSolution
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential R141ScalarCalculus R141GaussianIntegral
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Actual normalized Gaussian density, ordinary integral semantics explicit.
theorem normal_stein_solution (sup:SupExists (K:=K))(P:TailIntegral K)(h:K→K)
 (hk:∀w,0≤w→P.valid (kernel sup w))
 (htk:∀w,0≤w→P.valid (fun t=>t*kernel sup w t))
 (hl:∀w,0<w→P.valid (fun t=>t*linearKernel sup w t))
 (httk:P.valid (fun t=>t*t*rho sup t))
 (hhp:P.valid (fun t=>h t*rho sup t))(hhm:P.valid (fun t=>h (-t)*rho sup t))
 (hLip:∀x y,Bound (mag (y-x)) (h y-h x))
 (Q:TailPieces P (fun t=>(h t-normalMean sup P h)*rho sup t))
 (hv:∀x,P.valid (fun t=>(h (oriented x t)-normalMean sup P h)*kernel sup (mag x) t)):
 let H:=fun x=>h x-normalMean sup P h
 let g:=steinG sup P H
 let J:=steinJ sup P H
 (∀x,Bound (mag x+1) (H x))∧
 GaussianTailMoments H g J (tailA sup P) (tailB sup P) (tailC sup P H)∧LocalSlope g J:=by
 let H:=fun x=>h x-normalMean sup P h
 have h0:=normal_mean_centered_bound sup P h (hk 0 (by grind)) (htk 0 (by grind)) httk hhp hhm hLip
 have hHL:∀x y,Bound (mag (y-x)) (H y-H x):=by
   intro x y
   have h:=hLip x y
   unfold H Bound at *;grind
 have hEq:(fun t=>H (-t)*rho sup (-t))=(fun t=>H (-t)*rho sup t):=by funext t;rw[rho_even]
 have hCent:P.I (fun t=>H t*rho sup t)+P.I (fun t=>H (-t)*rho sup (-t))=0:=by rw[hEq];exact h0.2
 exact ⟨h0.1,stein_g_moments sup P H hk htk hl hv hHL,stein_g_derivative sup P H Q hCent hHL⟩
end R141GaussianSteinSolution
#print axioms R141GaussianSteinSolution.normal_stein_solution

