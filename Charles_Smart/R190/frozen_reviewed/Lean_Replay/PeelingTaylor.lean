import PeelingScaling
namespace PeelingTaylor
open Lean.Grind PeelingResidual PeelingScaling
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
theorem div_pos (a b:K)(ha:0<a)(hb:0<b):0<a/b:=by
 have hi:0<b⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hb
 have h:=OrderedRing.mul_pos ha hi
 grind
theorem div_nonneg (a b:K)(ha:0≤a)(hb:0<b):0≤a/b:=by
 have hi:0≤b⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (show 0≤b by grind)
 have h:=OrderedRing.mul_nonneg ha hi
 grind
def sq (x:K):K:=x*x
def cb (x:K):K:=x*x*x
def AbsLE (x a:K):Prop:= -a≤x∧x≤a
theorem sq_nonneg (a:K):0≤sq a:=by
 unfold sq
 by_cases h:0≤a
 · exact OrderedRing.mul_nonneg h h
 · have h1:=OrderedRing.mul_nonneg (show 0≤-a by grind) (show 0≤-a by grind);grind
theorem mul_bound (c x a:K)(hc:0≤c)(h:AbsLE x a):AbsLE (c*x) (c*a):=by
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h.1 hc
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h.2 hc
 exact ⟨by grind,h2⟩
structure RadialIntegral (K:Type)[Field K][LE K] where
 I:(K→K)→K→K→K
 OK:(K→K)→Prop
 addOK:∀f g,OK f→OK g→OK (fun t=>f t+g t)
 scaleOK:∀f c,OK f→OK (fun t=>c*f t)
 constOK:∀c,OK (fun _=>c)
 congr:∀f g a b,OK f→OK g→(∀t,a≤t→t≤b→f t=g t)→I f a b=I g a b
 add:∀f g a b,OK f→OK g→I (fun t=>f t+g t) a b=I f a b+I g a b
 scale:∀f c a b,OK f→I (fun t=>c*f t) a b=c*I f a b
 const:∀c a b,a≤b→I (fun _=>c) a b=c*(b-a)
 interval:∀f a b c,a≤b→b≤c→OK f→I f a c=I f a b+I f b c
 mono:∀f g a b,a≤b→OK f→OK g→(∀t,a≤t→t≤b→f t≤g t)→I f a b≤I g a b
theorem integral_bound (J:RadialIntegral K)(f:K→K)(a b M:K)(hab:a≤b)(hOK:J.OK f)
 (h:∀t,a≤t→t≤b→AbsLE (f t) M):AbsLE (J.I f a b) (M*(b-a)):=by
 have h1:=J.mono (fun _=>-M) f a b hab (J.constOK _) hOK (fun t ht hb=>(h t ht hb).1)
 have h2:=J.mono f (fun _=>M) a b hab hOK (J.constOK _) (fun t ht hb=>(h t ht hb).2)
 rw[J.const _ _ _ hab] at h1 h2
 exact ⟨by grind,h2⟩
structure PowerLaw (K:Type)[Field K][LE K][LT K] where
 pow:K→K→K
 add:∀x a b,0<x→pow x (a+b)=pow x a*pow x b
 zero:∀x,0<x→pow x 0=1
theorem amp_identity (P:PowerLaw K)(f β χ:K)(hf:0<f):
 P.pow f (β-2)*sq (P.pow f (1-β/2)*χ)=sq χ:=by
 have h1:P.pow f (β-2)*P.pow f (1-β/2)*P.pow f (1-β/2)=1:=by
   rw[←P.add _ _ _ hf,←P.add _ _ _ hf,show β-2+(1-β/2)+(1-β/2)=0 by grind,P.zero _ hf]
 unfold sq
 grind
def correction (J:RadialIntegral K)(w A sin:K→K):K:=
 J.I (fun t=>w t*A t*sin t) 0 1 / J.I (fun t=>w t*A t) 0 1
def perturb (f A sin:K→K)(a c:K)(t:K):K:=f t+a*A t*(sin t-c)
theorem exact_radial_mass (J:RadialIntegral K)(w f A sin:K→K)(a:K)
 (hf:J.OK (fun t=>w t*f t))(hA:J.OK (fun t=>w t*A t))
 (hS:J.OK (fun t=>w t*A t*sin t))
 (hP:J.OK (fun t=>w t*perturb f A sin a (correction J w A sin) t))
 (hDen:J.I (fun t=>w t*A t) 0 1≠0):
 J.I (fun t=>w t*perturb f A sin a (correction J w A sin) t) 0 1=J.I (fun t=>w t*f t) 0 1:=by
 let c:=correction J w A sin
 let lin:=fun t=>w t*A t*sin t+(-c)*(w t*A t)
 have hLin:J.OK lin:=J.addOK _ _ hS (J.scaleOK _ _ hA)
 have hI:J.I lin 0 1=0:=by
   unfold lin
   rw[J.add _ _ _ _ hS (J.scaleOK _ _ hA),J.scale _ _ _ _ hA]
   have hc:c*J.I (fun t=>w t*A t) 0 1=J.I (fun t=>w t*A t*sin t) 0 1:=by unfold c correction;exact Field.div_mul_cancel hDen
   grind
 have hEq:=J.congr (fun t=>w t*perturb f A sin a c t)
      (fun t=>w t*f t+a*lin t) 0 1 hP (J.addOK _ _ hf (J.scaleOK _ _ hLin))
      (fun t _ _=>by unfold perturb lin;grind)
 rw[hEq,J.add _ _ _ _ hf (J.scaleOK _ _ hLin),J.scale _ _ _ _ hLin,hI]
 grind
def biasConst (α β:K):K:=α*β*(1-β)/4
def secondConst (β:K):K:=β*(β-1)/2
def profile (J:RadialIntegral K)(w χ:K→K)(α β r:K):K:=biasConst α β*J.I (fun t=>w t*sq (χ t)) r 1
theorem profile_nonnegative (J:RadialIntegral K)(w χ:K→K)(α β r:K)
 (hα:0<α)(hβ:0<β)(hβ1:β<1)(hr:r≤1)(hW:∀t,r≤t→t≤1→0≤w t)
 (hOK:J.OK (fun t=>w t*sq (χ t))):
 0≤profile J w χ α β r:=by
 have hh:=J.mono (fun _=>(0:K)) (fun t=>w t*sq (χ t)) r 1 hr (J.constOK _) hOK
    (fun t ht h1=>OrderedRing.mul_nonneg (hW t ht h1) (sq_nonneg (χ t)))
 rw[J.const _ _ _ hr] at hh
 have hc:0≤biasConst α β:=by unfold biasConst;exact div_nonneg _ _ (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind)) (by grind)
 unfold profile
 exact OrderedRing.mul_nonneg hc (by grind)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem profile_outside (J:RadialIntegral K)(w χ:K→K)(α β r:K)(hr:r≤1)
 (hZero:∀t,r≤t→t≤1→χ t=0)(hOK:J.OK (fun t=>w t*sq (χ t))):
 profile J w χ α β r=0:=by
 have h:=J.congr (fun t=>w t*sq (χ t)) (fun _=>0) r 1 hOK (J.constOK 0)
   (fun t ht h1=>by rw[hZero t ht h1];unfold sq;grind)
 unfold profile
 rw[h,J.const _ _ _ hr];grind
theorem profile_positive (J:RadialIntegral K)(w χ:K→K)(α β r l h c:K)
 (hα:0<α)(hβ:0<β)(hβ1:β<1)(hr:r≤l)(hl:l<h)(hh:h≤1)(hc:0<c)
 (hW:∀t,r≤t→t≤1→0≤w t)(hLower:∀t,l≤t→t≤h→c≤w t*sq (χ t))
 (hOK:J.OK (fun t=>w t*sq (χ t))):
 0<profile J w χ α β r:=by
 let f:=fun t=>w t*sq (χ t)
 have hR:J.I f r 1=J.I f r l+J.I f l h+J.I f h 1:=by
   rw[J.interval f r l 1 hr (by grind) hOK,J.interval f l h 1 (by grind) hh hOK]
   grind
 have h0:∀a b,r≤a→a≤b→b≤1→0≤J.I f a b:=by
   intro a b ha hab hb
   have h:=J.mono (fun _=>(0:K)) f a b hab (J.constOK _) hOK (fun t ht hb'=>OrderedRing.mul_nonneg (hW t (by grind) (by grind)) (sq_nonneg (χ t)))
   rw[J.const _ _ _ hab] at h;grind
 have hL:=J.mono (fun _=>c) f l h (by grind) (J.constOK _) hOK hLower
 rw[J.const _ _ _ (by grind)] at hL
 have hPos:=OrderedRing.mul_pos hc (show 0<h-l by grind)
 have h1:=h0 r l (by grind) hr (by grind)
 have h2:=h0 h 1 (by grind) hh (by grind)
 have hp:0<J.I f r 1:=by grind
 have hB:0<biasConst α β:=by unfold biasConst;exact div_pos _ _ (OrderedRing.mul_pos (OrderedRing.mul_pos hα hβ) (by grind)) (by grind)
 exact OrderedRing.mul_pos hB hp
-- Exact integrated second-order expansion, with the factor one-half from the
-- sine-square average. Remainder is the actual weighted Taylor remainder.
theorem bias_expansion (J:RadialIntegral K)(old new lin quad base rem:K→K)(α β a r:K)
 (hO:J.OK old)(hN:J.OK new)(hL:J.OK lin)(hQ:J.OK quad)(_hB:J.OK base)(hR:J.OK rem)
 (hTaylor:∀t,r≤t→t≤1→new t=old t+a*lin t+a*a*secondConst β*quad t+rem t):
 α*J.I old r 1-α*J.I new r 1-a*a*biasConst α β*J.I base r 1=
 -α*a*J.I lin r 1+α*a*a*β*(1-β)/2*(J.I quad r 1-J.I base r 1/2)-α*J.I rem r 1:=by
 have hA:=J.scaleOK lin a hL
 have hC:=J.scaleOK quad (a*a*secondConst β) hQ
 have hAdd1:=J.addOK old (fun t=>a*lin t) hO hA
 have hAdd2:=J.addOK (fun t=>old t+a*lin t) (fun t=>a*a*secondConst β*quad t) hAdd1 hC
 have hEq:=J.congr new (fun t=>old t+a*lin t+a*a*secondConst β*quad t+rem t) r 1 hN (J.addOK _ _ hAdd2 hR) hTaylor
 rw[hEq,J.add _ _ _ _ hAdd2 hR,J.add _ _ _ _ hAdd1 hC,J.add _ _ _ _ hO hA,J.scale _ _ _ _ hL,J.scale _ _ _ _ hQ]
 unfold biasConst secondConst
 grind
theorem normalized_bias_bound (J:RadialIntegral K)(old new lin quad base rem:K→K)(α β a r L Q C:K)
 (hα:0<α)(hβ:0<β)(hβ1:β<1)(ha:0<a)
 (hO:J.OK old)(hN:J.OK new)(hL:J.OK lin)(hQ:J.OK quad)(hB:J.OK base)(hR:J.OK rem)
 (hTaylor:∀t,r≤t→t≤1→new t=old t+a*lin t+a*a*secondConst β*quad t+rem t)
 (hLbd:AbsLE (J.I lin r 1) L)(hQbd:AbsLE (J.I quad r 1-J.I base r 1/2) Q)
 (hRbd:AbsLE (J.I rem r 1) (C*a*a*a)):
 AbsLE ((α*J.I old r 1-α*J.I new r 1)/(a*a)-biasConst α β*J.I base r 1)
       (α*L/a+α*β*(1-β)*Q/2+α*C*a):=by
 have h:=bias_expansion J old new lin quad base rem α β a r hO hN hL hQ hB hR hTaylor
 have hAA:0<a*a:=OrderedRing.mul_pos ha ha
 have hInv:0<(a*a)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hAA
 have hc:a*a*(a*a)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hC:a*a*a*(a*a)⁻¹=a:=by grind
 have hX:0≤α*a:=OrderedRing.mul_nonneg (by grind) (by grind)
 have hY:0≤α*a*a*β*(1-β)/2:=div_nonneg _ _ (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hX (by grind)) (by grind)) (by grind)) (by grind)
 have h1:=mul_bound (α*a) _ L hX hLbd
 have h2:=mul_bound (α*a*a*β*(1-β)/2) _ Q hY hQbd
 have h3:=mul_bound α _ (C*a*a*a) (by grind) hRbd
 have hh:AbsLE (α*J.I old r 1-α*J.I new r 1-a*a*biasConst α β*J.I base r 1)
    (α*a*L+α*a*a*β*(1-β)/2*Q+α*(C*a*a*a)):=by unfold AbsLE at *;grind
 have h4:=mul_bound ((a*a)⁻¹) _ _ (by grind) hh
 have hac:a*a⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hEq:a*(a*a)⁻¹=a⁻¹:=by grind
 have hLeft:(a*a)⁻¹*(α*J.I old r 1-α*J.I new r 1-a*a*biasConst α β*J.I base r 1)=
   (α*J.I old r 1-α*J.I new r 1)/(a*a)-biasConst α β*J.I base r 1:=by grind
 have hRight:(a*a)⁻¹*(α*a*L+α*a*a*β*(1-β)/2*Q+α*(C*a*a*a))=
   α*L/a+α*β*(1-β)*Q/2+α*C*a:=by grind
 rw[hLeft,hRight] at h4
 exact h4
#print axioms PeelingTaylor.amp_identity
#print axioms PeelingTaylor.exact_radial_mass
#print axioms PeelingTaylor.profile_positive
#print axioms PeelingTaylor.bias_expansion
#print axioms PeelingTaylor.normalized_bias_bound

theorem mul_two_bounds (x y a b:K)(_ha:0≤a)(hb:0≤b)(hX:AbsLE x a)(hY:AbsLE y b):AbsLE (x*y) (a*b):=by
 by_cases h:0≤x
 · have h1:=OrderedRing.mul_le_mul_of_nonneg_left hY.1 h
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hY.2 h
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right hX.2 hb
   exact ⟨by grind,by grind⟩
 · have h0:0≤-x:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hY.1 h0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hY.2 h0
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show -x≤a from by have:=hX.1;grind) hb
   exact ⟨by grind,by grind⟩
theorem linear_primitive (J:RadialIntegral K)(g sin:K→K)(c r E M δ:K)
 (hG:J.OK g)(hS:J.OK (fun t=>g t*sin t))(hP:J.OK (fun t=>g t*(sin t-c)))
 (_hE:0≤E)(hM:0≤M)(hδ:0≤δ)
 (hc:AbsLE c δ)(hs:AbsLE (J.I (fun t=>g t*sin t) r 1) E)(hg:AbsLE (J.I g r 1) M):
 AbsLE (J.I (fun t=>g t*(sin t-c)) r 1) (E+δ*M):=by
 have hEq:=J.congr (fun t=>g t*(sin t-c)) (fun t=>g t*sin t+(-c)*g t) r 1 hP
   (J.addOK _ _ hS (J.scaleOK _ _ hG)) (fun t _ _=>by grind)
 rw[hEq,J.add _ _ _ _ hS (J.scaleOK _ _ hG),J.scale _ _ _ _ hG]
 have h:=mul_two_bounds c (J.I g r 1) δ M hδ hM hc hg
 unfold AbsLE at *
 grind
theorem square_primitive (J:RadialIntegral K)(g sin cosTwo:K→K)(c r E M δ:K)
 (hG:J.OK g)(hS:J.OK (fun t=>g t*sin t))(hC:J.OK (fun t=>g t*cosTwo t))
 (hP:J.OK (fun t=>g t*sq (sin t-c)))
 (hTrig:∀t,r≤t→t≤1→sq (sin t)=(1-cosTwo t)/2)
 (_hE:0≤E)(hM:0≤M)(hδ:0≤δ)(hc:AbsLE c δ)
 (hCos:AbsLE (J.I (fun t=>g t*cosTwo t) r 1) E)
 (hSin:AbsLE (J.I (fun t=>g t*sin t) r 1) M)(hg:AbsLE (J.I g r 1) M):
 AbsLE (J.I (fun t=>g t*sq (sin t-c)) r 1-J.I g r 1/2)
       (E/2+2*δ*M+δ*δ*M):=by
 let f1:=fun t=>(1/2:K)*g t+(-1/2)*(g t*cosTwo t)
 let f2:=fun t=>f1 t+(-2*c)*(g t*sin t)
 have h1:J.OK f1:=J.addOK _ _ (J.scaleOK _ _ hG) (J.scaleOK _ _ hC)
 have h2:J.OK f2:=J.addOK _ _ h1 (J.scaleOK _ _ hS)
 have hEq:=J.congr (fun t=>g t*sq (sin t-c)) (fun t=>f2 t+(c*c)*g t) r 1 hP
   (J.addOK _ _ h2 (J.scaleOK _ _ hG)) (fun t ht h1=>by
      have hh:=hTrig t ht h1
      unfold f2 f1 sq at *
      grind)
 rw[hEq,J.add _ _ _ _ h2 (J.scaleOK _ _ hG)]
 unfold f2
 rw[J.add _ _ _ _ h1 (J.scaleOK _ _ hS),J.scale _ _ _ _ hS,J.scale _ _ _ _ hG]
 unfold f1
 rw[J.add _ _ _ _ (J.scaleOK _ _ hG) (J.scaleOK _ _ hC),J.scale _ _ _ _ hG,J.scale _ _ _ _ hC]
 have hA:=mul_two_bounds c (J.I (fun t=>g t*sin t) r 1) δ M hδ hM hc hSin
 have hCC:=mul_two_bounds c c δ δ hδ hδ hc hc
 have hDD:0≤δ*δ:=OrderedRing.mul_nonneg hδ hδ
 have hB:=mul_two_bounds (c*c) (J.I g r 1) (δ*δ) M hDD hM hCC hg
 unfold AbsLE at *
 grind
end PeelingTaylor
#print axioms PeelingTaylor.linear_primitive
#print axioms PeelingTaylor.square_primitive

