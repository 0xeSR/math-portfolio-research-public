import LayeredPeeling
import SmartPeeling
namespace PeelingSlowZone
open Lean.Grind LayeredPeeling SmartPeeling
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sq (x:K):K:=x*x
def cb (x:K):K:=x*x*x
def fifth (x:K):K:=x*x*x*x*x
theorem square_mono (x y:K)(hx:0≤x)(h:x≤y):x*x≤y*y:=by
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h hx
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤y by grind)
 grind
theorem square_reflect (x y:K)(hy:0≤y)(h:x*x≤y*y):x≤y:=by
 by_cases he:x≤y
 · exact he
 · have hx:0<x:=by grind
   have h1:=OrderedRing.mul_lt_mul_of_pos_right (show y<x by grind) hx
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show y≤x by grind) hy
   grind
theorem root_comparison (r q c C:K)(hr:0<r)(hq:0<q)
 (hc:0<c)(hC:0<C)(hc2:c*c=1/2)(hC2:C*C=3/2)
 (hD:q*q/2≤r*r∧r*r≤3*(q*q)/2):
 c*q≤r∧r≤C*q:=by
 have h1:=OrderedRing.mul_pos hc hq
 have h2:=OrderedRing.mul_pos hC hq
 constructor
 · apply square_reflect _ _ (by grind)
   have hEq:(c*q)*(c*q)=(c*c)*(q*q):=by grind
   rw[hEq,hc2];grind
 · apply square_reflect _ _ (by grind)
   have hEq:(C*q)*(C*q)=(C*C)*(q*q):=by grind
   rw[hEq,hC2];grind
theorem root_rough (r q:K)(hr:0<r)(hq:0<q)
 (hD:q*q/2≤r*r∧r*r≤3*(q*q)/2):q/2≤r∧r≤2*q:=by
 constructor
 · apply square_reflect _ _ (by grind)
   have hp:=OrderedRing.mul_nonneg (show 0≤q by grind) (show 0≤q by grind)
   grind
 · apply square_reflect _ _ (by grind)
   have hp:=OrderedRing.mul_nonneg (show 0≤q by grind) (show 0≤q by grind)
   grind

theorem root_delta_scaled (r q μ:K)(hr:0<r)(hq:0<q)(hm:0≤μ)
 (hD: -μ≤r*r-q*q∧r*r-q*q≤μ):
 -μ≤(r-q)*q∧(r-q)*q≤μ:=by
 by_cases h:q≤r
 · have h1:=OrderedRing.mul_nonneg (show 0≤r-q by grind) (show 0≤q by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show q≤r+q by grind) (show 0≤r-q by grind)
   grind
 · have h1:=OrderedRing.mul_nonneg (show 0≤q-r by grind) (show 0≤q by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show q≤r+q by grind) (show 0≤q-r by grind)
   grind

theorem inverse_delta_scaled (r q μ:K)(hr:0<r)(hq:0<q)(hm:0≤μ)
 (hD: -μ≤r*r-q*q∧r*r-q*q≤μ)(hRatio:q/2≤r):
 -2*μ≤(r⁻¹*q-1)*(q*q) ∧ (r⁻¹*q-1)*(q*q)≤2*μ:=by
 have hi:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
 have hrC:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hd:=root_delta_scaled r q μ hr hq hm hD
 have hQ:0≤r⁻¹*q:=OrderedRing.mul_nonneg (by grind) (by grind)
 have hR:=OrderedRing.mul_le_mul_of_nonneg_right (show q≤2*r by grind) (show 0≤r⁻¹ by grind)
 have hR2:r⁻¹*q≤2:=by grind
 have eq:(r⁻¹*q-1)*(q*q)=((q-r)*q)*(r⁻¹*q):=by grind
 rw[eq]
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show -μ≤(q-r)*q by grind) hQ
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show (q-r)*q≤μ by grind) hQ
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hR2 hm
 grind
theorem inverse_cube_delta_scaled (r q μ:K)(hr:0<r)(hq:0<q)(hm:0≤μ)
 (hD: -μ≤r*r-q*q∧r*r-q*q≤μ)(hRatio:q/2≤r):
 -14*μ≤(cb (r⁻¹)-cb (q⁻¹))*fifth q ∧(cb (r⁻¹)-cb (q⁻¹))*fifth q≤14*μ:=by
 let a:=r⁻¹*q
 have hI:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
 have hQ:0<q⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hq
 have hrC:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hqC:q*q⁻¹=1:=Field.mul_inv_cancel (by grind)
 have ha:0≤a:=OrderedRing.mul_nonneg (by grind) (by grind)
 have hR:=OrderedRing.mul_le_mul_of_nonneg_right (show q≤2*r by grind) (show 0≤r⁻¹ by grind)
 have ha2:a≤2:=by unfold a;grind
 have hA:=inverse_delta_scaled r q μ hr hq hm hD hRatio
 change -2*μ≤(a-1)*(q*q)∧(a-1)*(q*q)≤2*μ at hA
 have hn:0≤a*a+a+1:=by have:=OrderedRing.mul_nonneg ha ha;grind
 have hsq:=square_mono a 2 ha ha2
 have hb:a*a+a+1≤7:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hA.1 hn
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hA.2 hn
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hb (show 0≤2*μ by grind)
 have he:(cb (r⁻¹)-cb (q⁻¹))*fifth q=((a-1)*(q*q))*(a*a+a+1):=by
   unfold cb fifth a
   grind
 rw[he]
 grind

theorem inverse_root_delta_scaled (r q μ:K)(hr:0<r)(hq:0<q)(hm:0≤μ)
 (hD: -μ≤r*r-q*q∧r*r-q*q≤μ)(hRatio:q/2≤r):
 -2*μ≤(r⁻¹-q⁻¹)*cb q ∧(r⁻¹-q⁻¹)*cb q≤2*μ:=by
 have hqC:q*q⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h:=inverse_delta_scaled r q μ hr hq hm hD hRatio
 have he:(r⁻¹-q⁻¹)*cb q=(r⁻¹*q-1)*(q*q):=by unfold cb;grind
 rw[he];exact h


theorem inverse_root_delta (r q p μ:K)(hr:0<r)(hq:0<q)(hp:0<p)(hm:0≤μ)
 (hpq:p≤q)(hD: -μ≤r*r-q*q∧r*r-q*q≤μ)(hRatio:q/2≤r):
 -2*μ/(cb p)≤r⁻¹-q⁻¹∧r⁻¹-q⁻¹≤2*μ/(cb p):=by
 have h:=inverse_root_delta_scaled r q μ hr hq hm hD hRatio
 have hP:0<cb p:=OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) hp
 have hQ:0<cb q:=OrderedRing.mul_pos (OrderedRing.mul_pos hq hq) hq
 have hc1:=square_mono p q (by grind) hpq
 have hc2:=OrderedRing.mul_le_mul_of_nonneg_right hc1 (show 0≤p by grind)
 have hc3:=OrderedRing.mul_le_mul_of_nonneg_left hpq (show 0≤q*q by exact OrderedRing.mul_nonneg (by grind) (by grind))
 have hCmp:cb p≤cb q:=by unfold cb;grind
 have hIp:0<(cb p)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hP
 have hIq:0<(cb q)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hQ
 have hcp:(cb p)*(cb p)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hcq:(cb q)*(cb q)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hCmp
     (OrderedRing.mul_nonneg (show 0≤(cb p)⁻¹ by grind) (show 0≤(cb q)⁻¹ by grind))
 have hInv:(cb q)⁻¹≤(cb p)⁻¹:=by
   have hEq1:cb p*((cb p)⁻¹*(cb q)⁻¹)=(cb q)⁻¹:=by grind
   have hEq2:cb q*((cb p)⁻¹*(cb q)⁻¹)=(cb p)⁻¹:=by grind
   rw[hEq1,hEq2] at hMul
   exact hMul
 have hA:=OrderedRing.mul_le_mul_of_nonneg_right h.1 (show 0≤(cb q)⁻¹ by grind)
 have hB:=OrderedRing.mul_le_mul_of_nonneg_right h.2 (show 0≤(cb q)⁻¹ by grind)
 have hEq:(r⁻¹-q⁻¹)*cb q*(cb q)⁻¹=r⁻¹-q⁻¹:=by grind
 rw[hEq] at hA hB
 have hE:=OrderedRing.mul_le_mul_of_nonneg_left hInv (show 0≤2*μ by grind)
 grind

theorem inverse_cube_delta (r q μ:K)(hr:0<r)(hq:0<q)(hm:0≤μ)
 (hD: -μ≤r*r-q*q∧r*r-q*q≤μ)(hRatio:q/2≤r):
 -14*μ*(fifth q)⁻¹≤cb (r⁻¹)-cb (q⁻¹)∧
 cb (r⁻¹)-cb (q⁻¹)≤14*μ*(fifth q)⁻¹:=by
 have h:=inverse_cube_delta_scaled r q μ hr hq hm hD hRatio
 have hF:0<fifth q:=by unfold fifth;exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hq hq) hq) hq) hq
 have hi:0<(fifth q)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hF
 have hc:fifth q*(fifth q)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h.1 (show 0≤(fifth q)⁻¹ by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h.2 (show 0≤(fifth q)⁻¹ by grind)
 have he:(cb (r⁻¹)-cb (q⁻¹))*fifth q*(fifth q)⁻¹=cb (r⁻¹)-cb (q⁻¹):=by grind
 rw[he] at h1 h2
 exact ⟨h1,h2⟩

structure Integral0 (K:Type) [Field K] [LE K] where
 I:(K→K)→K→K
 OK:(K→K)→K→Prop
 subOK:∀f g z,OK f z→OK g z→OK (fun x=>f x-g x) z
 scaleOK:∀f c z,OK f z→OK (fun x=>c*f x) z
 sub:∀f g z,OK f z→OK g z→I (fun x=>f x-g x) z=I f z-I g z
 scale:∀f c z,OK f z→I (fun x=>c*f x) z=c*I f z
 mono:∀f g z,0≤z→OK f z→OK g z→(∀x,0≤x→x≤z→f x≤g x)→I f z≤I g z

set_option maxHeartbeats 2000000 in
theorem sensitivity_bound (J:Integral0 K)(r q:K→K)(p A μ z Iy zy:K)
 (hp:0<p)(hA:0<A)(hm:0≤μ)(hz:0≤z)
 (hr:∀t,0≤t→t≤z→0<r t)(hq:∀t,0≤t→t≤z→p≤q t)
 (hD:∀t,0≤t→t≤z→-μ≤r t*r t-q t*q t∧r t*r t-q t*q t≤μ)
 (hRatio:∀t,0≤t→t≤z→q t/2≤r t)
 (hOKr:J.OK (fun t=>cb ((r t)⁻¹)) z)(hOKq:J.OK (fun t=>cb ((q t)⁻¹)) z)
 (hOK5:J.OK (fun t=>(fifth (q t))⁻¹) z)
 (hIy:Iy= -A*J.I (fun t=>cb ((r t)⁻¹)) z+(r 0)⁻¹-(r z)⁻¹)
 (hBase:0= -A*J.I (fun t=>cb ((q t)⁻¹)) z+(q 0)⁻¹-(q z)⁻¹)
 (hTail:A*J.I (fun t=>(fifth (q t))⁻¹) z≤1/(3*cb p))
 (hZ:zy= -(r z)*Iy):
 -9*μ/(cb p)*(r z)≤zy∧zy≤9*μ/(cb p)*(r z):=by
 have hI1:=J.mono (fun t=> -14*μ*(fifth (q t))⁻¹)
       (fun t=>cb ((r t)⁻¹)-cb ((q t)⁻¹)) z hz (J.scaleOK _ _ _ hOK5) (J.subOK _ _ _ hOKr hOKq) (fun t ht htz=>
        (inverse_cube_delta (r t) (q t) μ (hr t ht htz) (by have:=hq t ht htz;grind) hm (hD t ht htz) (hRatio t ht htz)).1)
 have hI2:=J.mono (fun t=>cb ((r t)⁻¹)-cb ((q t)⁻¹))
       (fun t=>14*μ*(fifth (q t))⁻¹) z hz (J.subOK _ _ _ hOKr hOKq) (J.scaleOK _ _ _ hOK5) (fun t ht htz=>
        (inverse_cube_delta (r t) (q t) μ (hr t ht htz) (by have:=hq t ht htz;grind) hm (hD t ht htz) (hRatio t ht htz)).2)
 rw[J.sub _ _ _ hOKr hOKq,J.scale _ _ _ hOK5] at hI1 hI2
 have hB0:=inverse_root_delta (r 0) (q 0) p μ (hr 0 (by grind) hz) (by have:=hq 0 (by grind) hz;grind) hp hm
   (hq 0 (by grind) hz) (hD 0 (by grind) hz) (hRatio 0 (by grind) hz)
 have hBz:=inverse_root_delta (r z) (q z) p μ (hr z hz (by grind)) (by have:=hq z hz (by grind);grind) hp hm
   (hq z hz (by grind)) (hD z hz (by grind)) (hRatio z hz (by grind))
 have hL:=OrderedRing.mul_le_mul_of_nonneg_left hI1 (show 0≤A by grind)
 have hU:=OrderedRing.mul_le_mul_of_nonneg_left hI2 (show 0≤A by grind)
 have hT:=OrderedRing.mul_le_mul_of_nonneg_left hTail (show 0≤14*μ by grind)
 have hPC:0<cb p:=OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) hp
 have hcan:(cb p)*(cb p)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hcan2:(3*cb p)*(3*cb p)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hEq:(3*cb p)⁻¹=(cb p)⁻¹/3:=by
   have h1:(3*cb p)*((cb p)⁻¹/3)=1:=by grind
   grind
 have hT':14*μ*(1/(3*cb p))≤5*μ/(cb p):=by
   have h1:0<(cb p)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hPC
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show (14:K)/3≤5 by grind)
     (OrderedRing.mul_nonneg hm (show 0≤(cb p)⁻¹ by grind))
   have h3:14*μ*(1/(3*cb p))= (14/3)*μ*(cb p)⁻¹:=by
     change 14*μ*(1/(3*cb p))= _
     rw[show (1:K)/(3*cb p)=(3*cb p)⁻¹ by grind,hEq]
     grind
   rw[h3]
   exact (by grind)
 have hR:=hr z hz (by grind)
 clear hr hq hD hRatio
 have hTU:=Std.le_trans hT hT'
 have hY:-9*μ/(cb p)≤Iy∧Iy≤9*μ/(cb p):=by
   grind
 have hh1:=OrderedRing.mul_le_mul_of_nonneg_right hY.1 (show 0≤r z by grind)
 have hh2:=OrderedRing.mul_le_mul_of_nonneg_right hY.2 (show 0≤r z by grind)
 grind

theorem D_bounds (p A z err μ:K)(_hp:0<p)(hA:0≤A)(hz:0≤z)
 (_hm:0≤μ)(hμ:2*μ≤p*p)(hErr:-μ≤err∧err≤μ):
 (p*p+2*A*z)/2≤p*p+2*A*z+err∧
 p*p+2*A*z+err≤3*(p*p+2*A*z)/2:=by
 have h:=OrderedRing.mul_nonneg hA hz
 grind
theorem slope_bounds (r q p A dist ξ c C:K)
 (hr:0<r)(hq:0<q)(hp:0<p)(hA:0<A)(_hd:0≤dist)(_hξ:0<ξ)
 (hc:0<c)(hC:0<C)(hc2:c*c=1/2)(hC2:C*C=3/2)
 (hD:q*q/2≤r*r∧r*r≤3*(q*q)/2)
 (hQ:p+c*A*dist≤q∧q≤p+C*A*dist)
 (hDist:dist≤ξ/2)(hP:p≤A*ξ/16):
 A*dist/2≤r∧r≤A*ξ:=by
 have hRoots:=root_comparison r q c C hr hq hc hC hc2 hC2 hD
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hQ.1 (show 0≤c by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hQ.2 (show 0≤C by grind)
 have hCp:=square_reflect C 2 (by grind) (by rw[hC2];grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right hCp (show 0≤p by grind)
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hP (show (0:K)≤2 by grind)
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left hDist (show 0≤(3/2)*A by have:=OrderedRing.mul_nonneg (show (0:K)≤3/2 by grind) (show 0≤A by grind);grind)
 have h6:=OrderedRing.mul_nonneg (show 0≤c by grind) (show 0≤p by grind)
 have hE1:c*(p+c*A*dist)=c*p+A*dist/2:=by
   have h:c*c=1/2:=hc2
   have he:c*(p+c*A*dist)=c*p+(c*c)*A*dist:=by grind
   rw[he,h];grind
 have hE2:C*(p+C*A*dist)=C*p+(3/2)*A*dist:=by
   have he:C*(p+C*A*dist)=C*p+(C*C)*A*dist:=by grind
   rw[he,hC2]
 rw[hE1] at h1
 rw[hE2] at h2
 grind

def MeanSlopeInterface (q r:K→K)(a b A:K):Prop:=
 ∀L U:K,(∀x,a<x→x<b→L≤A*r x/q x∧A*r x/q x≤U)→
 L*(b-a)≤q b-q a∧q b-q a≤U*(b-a)
theorem q_bounds_from_derivative (q r:K→K)(a b A p c C:K)
 (hA:0<A)(_hp:0<p)(hc:0<c)(hC:0<C)(hc2:c*c=1/2)(hC2:C*C=3/2)
 (hQ0:q a=p)
 (hRoot:∀x,a<x→x<b→0<q x∧0<r x∧(q x*q x/2≤r x*r x∧r x*r x≤3*(q x*q x)/2))
 (hMean:MeanSlopeInterface q r a b A):
 p+c*A*(b-a)≤q b∧q b≤p+C*A*(b-a):=by
 have h:=hMean (c*A) (C*A) (by
   intro x hx hb
   obtain ⟨hq,hr,hD⟩:=hRoot x hx hb
   have hR:=root_comparison (r x) (q x) c C hr hq hc hC hc2 hC2 hD
   have hI:0<(q x)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hq
   have hCan:q x*(q x)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hR.1 (show 0≤(q x)⁻¹ by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hR.2 (show 0≤(q x)⁻¹ by grind)
   have hEq1:c*q x*(q x)⁻¹=c:=by grind
   have hEq2:C*q x*(q x)⁻¹=C:=by grind
   rw[hEq1] at h1;rw[hEq2] at h2
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0≤A by grind)
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤A by grind)
   exact ⟨by grind,by grind⟩)
 rw[hQ0] at h
 grind

theorem kink_order (rOuter rInner κ ξ p C:K)
 (hκ:0<κ)(hξ:0<ξ)(hp:p=κ*ξ/8)(_hC:0<C)(hC2:C*C=3/2)
 (hOuter:rOuter≤C*p)(hInner:κ*ξ/4≤rInner):
 rOuter<rInner:=by
 have h1:0<κ*ξ:=OrderedRing.mul_pos hκ hξ
 have h2:0<κ*ξ/8:=by
   have hI:0<(8:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hm:=OrderedRing.mul_pos h1 hI
   grind
 have h3:C<2:=by
   by_cases h:C<2
   · exact h
   · have hn:=square_mono 2 C (by grind) (by grind)
     rw[hC2] at hn
     grind
 have hM:=OrderedRing.mul_lt_mul_of_pos_right h3 (show 0<p by grind)
 grind
end PeelingSlowZone



#print axioms PeelingSlowZone.root_comparison
#print axioms PeelingSlowZone.inverse_root_delta
#print axioms PeelingSlowZone.inverse_cube_delta
#print axioms PeelingSlowZone.sensitivity_bound
#print axioms PeelingSlowZone.D_bounds
#print axioms PeelingSlowZone.q_bounds_from_derivative
#print axioms PeelingSlowZone.slope_bounds
#print axioms PeelingSlowZone.kink_order

