
import R141RealExponential
namespace R141ScalarCalculus
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Derivative (f d:K→K):Prop:=∀x eps:K,0<eps→∃delta:K,0<delta∧∀y,
 mag (y-x)≤delta→Bound (eps*mag (y-x)) (f y-f x-d x*(y-x))
theorem derivative_of_local (f d:K→K)(h:LocalSlope f d):Derivative f d:=by
 intro x eps he
 obtain ⟨delta,hd,hr,hl⟩:=h x eps he
 refine ⟨delta,hd,?_⟩
 intro y hy
 by_cases hxy:x≤y
 · have e:mag (y-x)=y-x:=by unfold mag;rw[if_pos (by grind)]
   rw[e] at hy ⊢
   exact hr y hxy (by grind)
 · have e:mag (y-x)=x-y:=by unfold mag;rw[if_neg (by grind)];grind
   rw[e] at hy ⊢
   have h:=hl y (by grind) (by grind)
   unfold Bound at *;grind
theorem local_of_derivative (f d:K→K)(h:Derivative f d):LocalSlope f d:=by
 intro x eps he
 obtain ⟨delta,hd,hr⟩:=h x eps he
 refine ⟨delta,hd,?_,?_⟩
 · intro y hxy hyd
   have e:mag (y-x)=y-x:=by unfold mag;rw[if_pos (by grind)]
   have h:=hr y (by rw[e];grind)
   rwa[e] at h
 · intro y hyx hyd
   have e:mag (y-x)=x-y:=by
     unfold mag;split<;>grind
   have h:=hr y (by rw[e];grind)
   rw[e] at h
   unfold Bound at *;grind
theorem first_order_bound (f d:K→K)(hf:Derivative f d)(x:K):
 ∃delta,0<delta∧∀y,mag (y-x)≤delta→Bound ((mag (d x)+1)*mag (y-x)) (f y-f x):=by
 obtain ⟨delta,hd,hr⟩:=hf x 1 (by grind)
 refine ⟨delta,hd,?_⟩
 intro y hy
 have h1:=hr y hy
 have h2:Bound (mag (d x)*mag (y-x)) (d x*(y-x)):=bounded_mul _ _ _ _ (mag_bound _) (mag_bound _)
 have h3:=bound_add _ _ _ _ h1 h2
 have e:(f y-f x-d x*(y-x))+d x*(y-x)=f y-f x:=by grind
 rw[e] at h3
 exact bound_relax _ _ _ h3 (by grind)
theorem derivative_chain (f df g dg:K→K)(hf:Derivative f df)(hg:Derivative g dg):
 Derivative (fun x=>g (f x)) (fun x=>dg (f x)*df x):=by
 classical
 intro x eps he
 let A:=mag (df x)+1
 let B:=mag (dg (f x))+1
 have hA:0<A:=by unfold A;have h:=mag_nonneg (df x);grind
 have hB:0<B:=by unfold B;have h:=mag_nonneg (dg (f x));grind
 let ef:=eps*(2*B)⁻¹
 let eg:=eps*(2*A)⁻¹
 have hef:0<ef:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have heg:0<eg:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 obtain ⟨df0,hdf0,hF⟩:=hf x ef hef
 obtain ⟨dg0,hdg0,hG⟩:=hg (f x) eg heg
 obtain ⟨d0,hd0,hFB⟩:=first_order_bound f df hf x
 let d1:=if df0≤d0 then df0 else d0
 let d2:=if d1≤dg0*A⁻¹ then d1 else dg0*A⁻¹
 have hAi:0<A⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hA
 have hd1:0<d1∧d1≤df0∧d1≤d0:=by unfold d1;split<;>grind
 have hdgA:0<dg0*A⁻¹:=OrderedRing.mul_pos hdg0 hAi
 have hd2:0<d2∧d2≤d1∧d2≤dg0*A⁻¹:=by unfold d2;split<;>grind
 have hAne:A≠0:=by grind
 have hBne:2*B≠0:=by grind
 have hAne':2*A≠0:=by grind
 have hAe:eg*A=eps/2:=by unfold eg;grind
 have hBe:B*ef=eps/2:=by unfold ef;grind
 refine ⟨d2,hd2.1,?_⟩
 intro y hy
 have hfy:=hF y (by grind)
 have hfb:=hFB y (by grind)
 have hmF:mag (f y-f x)≤A*mag (y-x):=mag_le _ _ hfb
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left (show mag (y-x)≤dg0*A⁻¹ by grind) (show 0≤A by grind)
 have eM:A*(dg0*A⁻¹)=dg0:=by grind
 rw[eM] at hM
 have hM':mag (f y-f x)≤dg0:=by grind
 have hgy:=hG (f y) hM'
 have hD:Bound B (dg (f x)):=bound_relax _ _ _ (mag_bound _) (by unfold B;grind)
 have hR2:Bound (B*(ef*mag (y-x))) (dg (f x)*(f y-f x-df x*(y-x))):=bounded_mul _ _ _ _ hD hfy
 have hT1:=OrderedRing.mul_le_mul_of_nonneg_left hmF (show 0≤eg by grind)
 have hR1:Bound (eg*(A*mag (y-x))) (g (f y)-g (f x)-dg (f x)*(f y-f x)):=bound_relax _ _ _ hgy hT1
 have hR:=bound_add _ _ _ _ hR1 hR2
 have hEq:(g (f y)-g (f x)-dg (f x)*(f y-f x))+dg (f x)*(f y-f x-df x*(y-x))=
   g (f y)-g (f x)-dg (f x)*df x*(y-x):=by grind
 rw[hEq] at hR
 have ee1:eg*(A*mag (y-x))=(eg*A)*mag (y-x):=by grind
 have ee2:B*(ef*mag (y-x))=(B*ef)*mag (y-x):=by grind
 rw[ee1,ee2,hAe,hBe] at hR
 exact bound_relax _ _ _ hR (by grind)
end R141ScalarCalculus
#print axioms R141ScalarCalculus.derivative_chain

namespace R141ScalarCalculus
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141Determinant R141ScalarStein R141RealExponential
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem derivative_constant (c:K):Derivative (fun _=>c) (fun _=>0):=by
 intro x eps he
 refine ⟨1,by grind,?_⟩
 intro y hy
 have h:=OrderedRing.mul_nonneg (show 0≤eps by grind) (mag_nonneg (y-x))
 unfold Bound;grind
theorem derivative_linear (c b:K):Derivative (fun x=>c*x+b) (fun _=>c):=by
 intro x eps he
 refine ⟨1,by grind,?_⟩
 intro y hy
 have h:=OrderedRing.mul_nonneg (show 0≤eps by grind) (mag_nonneg (y-x))
 unfold Bound;grind
theorem derivative_mul (f df g dg:K→K)(hf:Derivative f df)(hg:Derivative g dg):
 Derivative (fun x=>f x*g x) (fun x=>df x*g x+f x*dg x):=by
 classical
 intro x eps he
 let A:=mag (df x)+1
 let B:=mag (dg x)+1
 let C:=mag (f x)+1
 let D:=mag (g x)+1
 have hA:0<A:=by unfold A;have h:=mag_nonneg (df x);grind
 have hB:0<B:=by unfold B;have h:=mag_nonneg (dg x);grind
 have hC:0<C:=by unfold C;have h:=mag_nonneg (f x);grind
 have hD:0<D:=by unfold D;have h:=mag_nonneg (g x);grind
 let ef:=eps*(3*D)⁻¹
 let eg:=eps*(3*C)⁻¹
 let dmax:=eps*(3*(A*B))⁻¹
 have hef:0<ef:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have heg:0<eg:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have hAB:0<A*B:=OrderedRing.mul_pos hA hB
 have hdm:0<dmax:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 obtain ⟨df0,hdf0,hF⟩:=hf x ef hef
 obtain ⟨dg0,hdg0,hG⟩:=hg x eg heg
 obtain ⟨df1,hdf1,hFB⟩:=first_order_bound f df hf x
 obtain ⟨dg1,hdg1,hGB⟩:=first_order_bound g dg hg x
 let d1:=if df0≤dg0 then df0 else dg0
 let d2:=if df1≤dg1 then df1 else dg1
 let d3:=if d1≤d2 then d1 else d2
 let d4:=if d3≤dmax then d3 else dmax
 have h1:0<d1∧d1≤df0∧d1≤dg0:=by unfold d1;split<;>grind
 have h2:0<d2∧d2≤df1∧d2≤dg1:=by unfold d2;split<;>grind
 have h3:0<d3∧d3≤d1∧d3≤d2:=by unfold d3;split<;>grind
 have h4:0<d4∧d4≤d3∧d4≤dmax:=by unfold d4;split<;>grind
 have hcne:3*C≠0:=by grind
 have hdne:3*D≠0:=by grind
 have habne:3*(A*B)≠0:=by grind
 have hCe:C*eg=eps/3:=by unfold eg;grind
 have hDe:D*ef=eps/3:=by unfold ef;grind
 have hABd:(A*B)*dmax=eps/3:=by unfold dmax;grind
 refine ⟨d4,h4.1,?_⟩
 intro y hy
 let t:=mag (y-x)
 have ht:0≤t:=mag_nonneg _
 have hfy:=hF y (by unfold t at *;grind)
 have hgy:=hG y (by unfold t at *;grind)
 have hfb:=hFB y (by unfold t at *;grind)
 have hgb:=hGB y (by unfold t at *;grind)
 have hcB:Bound C (f x):=bound_relax _ _ _ (mag_bound _) (by unfold C;grind)
 have hdB:Bound D (g x):=bound_relax _ _ _ (mag_bound _) (by unfold D;grind)
 have hR1:Bound (D*(ef*t)) (g x*(f y-f x-df x*(y-x))):=bounded_mul _ _ _ _ hdB hfy
 have hR2:Bound (C*(eg*t)) (f x*(g y-g x-dg x*(y-x))):=bounded_mul _ _ _ _ hcB hgy
 have hR3:Bound ((A*t)*(B*t)) ((f y-f x)*(g y-g x)):=bounded_mul _ _ _ _ hfb hgb
 have he1:D*(ef*t)=(eps/3)*t:=by
   have e:D*(ef*t)=(D*ef)*t:=by grind
   rw[e,hDe]
 have he2:C*(eg*t)=(eps/3)*t:=by
   have e:C*(eg*t)=(C*eg)*t:=by grind
   rw[e,hCe]
 have htmax:t≤dmax:=by unfold t;grind
 have hT:=OrderedRing.mul_le_mul_of_nonneg_left htmax (show 0≤A*B by grind)
 rw[hABd] at hT
 have hT2:=OrderedRing.mul_le_mul_of_nonneg_right hT ht
 have hR3b:(A*t)*(B*t)≤(eps/3)*t:=by
   have e:(A*t)*(B*t)=((A*B)*t)*t:=by grind
   rwa[e]
 rw[he1] at hR1
 rw[he2] at hR2
 have hR3':=bound_relax _ _ _ hR3 hR3b
 have h:=bound_add _ _ _ _ (bound_add _ _ _ _ hR1 hR2) hR3'
 have hEq:(g x*(f y-f x-df x*(y-x))+f x*(g y-g x-dg x*(y-x)))+(f y-f x)*(g y-g x)=
    f y*g y-f x*g x-(df x*g x+f x*dg x)*(y-x):=by grind
 rw[hEq] at h
 exact bound_relax _ _ _ h (by grind)
theorem derivative_add (f df g dg:K→K)(hf:Derivative f df)(hg:Derivative g dg):
 Derivative (fun x=>f x+g x) (fun x=>df x+dg x):=by
 classical
 intro x eps he
 obtain ⟨a,ha,hFa⟩:=hf x (eps/2) (by grind)
 obtain ⟨b,hb,hGb⟩:=hg x (eps/2) (by grind)
 let d:=if a≤b then a else b
 have hd:0<d∧d≤a∧d≤b:=by unfold d;split<;>grind
 refine ⟨d,hd.1,?_⟩
 intro y hy
 have h1:=hFa y (by grind)
 have h2:=hGb y (by grind)
 have h:=bound_add _ _ _ _ h1 h2
 unfold Bound at *;grind
theorem derivative_exp (sup:SupExists (K:=K)):Derivative (expReal sup) (expReal sup):=
 derivative_of_local _ _ (exp_local_slope sup)
end R141ScalarCalculus
#print axioms R141ScalarCalculus.derivative_mul
#print axioms R141ScalarCalculus.derivative_add

