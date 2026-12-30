import LayeredPeeling
namespace PeelingBump
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def ramp (t:K):K:=t*t*(3-2*t)
def primitive (t:K):K:=t*t*t*(1-t/2)
theorem ramp_bounds (t:K)(ht:0≤t)(h1:t≤1):0≤ramp t∧ramp t≤1:=by
 have hsq:0≤t*t:=OrderedRing.mul_nonneg ht ht
 have h:=OrderedRing.mul_nonneg hsq (show 0≤3-2*t by grind)
 have h2:=OrderedRing.mul_nonneg (show 0≤1-t by grind) (show 0≤1-t by grind)
 have h3:=OrderedRing.mul_nonneg h2 (show 0≤1+2*t by grind)
 unfold ramp;grind
theorem primitive_bounds (t:K)(ht:0≤t)(h1:t≤1):0≤primitive t∧primitive t≤1/2:=by
 have hsq:=OrderedRing.mul_nonneg ht ht
 have hcube:=OrderedRing.mul_nonneg hsq ht
 have h:=OrderedRing.mul_nonneg hcube (show 0≤1-t/2 by grind)
 have h2:=OrderedRing.mul_nonneg hsq (show 0≤1-t by grind)
 have h3:=OrderedRing.mul_nonneg (show 0≤1-t by grind) (show 0≤1+t+t*t-t*t*t by grind)
 unfold primitive
 grind

structure Bump (K:Type) [Field K] [LE K] [LT K] where
 lo:K
 hi:K
 amp:K
 mass:K
 delta:K
 height:K
 lohi:lo<hi
 ampPos:0<amp
 massPos:0<mass
 deltaPos:0<delta
 deltaSmall:2*delta≤hi-lo
 heightPos:0<height
 heightLe:height≤amp*amp
 massEq:height*(hi-lo-delta)=mass

theorem bump_exists (x y a m:K)(hxy:x<y)(ha:0<a)(hm:0<m)(hcap:m<a*a*(y-x)):
 ∃b:Bump K,b.lo=x∧b.hi=y∧b.amp=a∧b.mass=m :=by
 -- The useful exact parameter choice, recorded by bump_with below.
 have ha2:=OrderedRing.mul_pos ha ha
 have hI:0<(a*a)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ha2
 have hR:0<m/(a*a):=by have:=OrderedRing.mul_pos hm hI;grind
 have hR2:m/(a*a)<y-x:=by
   have h1:=OrderedRing.mul_lt_mul_of_pos_right hcap hI
   have h2:(a*a)*(a*a)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h3:a*a*(y-x)*(a*a)⁻¹=(y-x)*((a*a)*(a*a)⁻¹):=by grind
   rw[h3,h2] at h1
   grind
 let δ:K:=(y-x-m/(a*a))/2
 have hδ:0<δ:=by
   have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hh:=OrderedRing.mul_pos (show 0<y-x-m/(a*a) by grind) hi
   unfold δ;grind
 have hδ2:2*δ≤y-x:=by unfold δ;grind
 have hW:0<y-x-δ:=by grind
 let b:=m/(y-x-δ)
 have hB:0<b:=by
   have hI:0<(y-x-δ)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hW
   have hh:=OrderedRing.mul_pos hm hI
   unfold b;grind
 have he:b*(y-x-δ)=m:=Field.div_mul_cancel (by grind)
 have hle:b≤a*a:=by
   by_cases h:b≤a*a
   · exact h
   · have h1:=OrderedRing.mul_lt_mul_of_pos_right (show a*a<b by grind) hW
     rw[he] at h1
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show m/(a*a)≤y-x-δ by unfold δ;grind) (show 0≤a*a by grind)
     have hcan:(a*a)*(a*a)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have h3:a*a*(m/(a*a))=m*((a*a)*(a*a)⁻¹):=by grind
     rw[h3,hcan] at h2
     grind
 exact ⟨⟨x,y,a,m,δ,b,hxy,ha,hm,hδ,hδ2,hB,hle,he⟩,rfl,rfl,rfl,rfl⟩

noncomputable def profile (b:Bump K)(y:K):K:=by
 classical
 exact if y≤b.lo then 0 else if y≤b.lo+b.delta then b.height*ramp ((y-b.lo)/b.delta)
  else if y≤b.hi-b.delta then b.height
  else if y≤b.hi then b.height*ramp ((b.hi-y)/b.delta) else 0
noncomputable def antiderivative (b:Bump K)(y:K):K:=by
 classical
 exact if y≤b.lo then 0 else if y≤b.lo+b.delta then b.height*b.delta*primitive ((y-b.lo)/b.delta)
  else if y≤b.hi-b.delta then b.height*(y-b.lo-b.delta/2)
  else if y≤b.hi then b.mass-b.height*b.delta*primitive ((b.hi-y)/b.delta) else b.mass

theorem ratio_unit (a d:K)(hd:0<d)(ha:0≤a)(hb:a≤d):0≤a/d∧a/d≤1:=by
 have hi:0<d⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hd
 have h1:=OrderedRing.mul_nonneg ha (show 0≤d⁻¹ by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hb (show 0≤d⁻¹ by grind)
 have hc:d*d⁻¹=1:=Field.mul_inv_cancel (by grind)
 grind
theorem profile_bounds (b:Bump K)(y:K):0≤profile b y∧profile b y≤b.amp*b.amp:=by
 have hB:=b.heightPos
 have hL:=b.heightLe
 have ha:=b.ampPos
 have hd:=b.deltaPos
 unfold profile
 split
 · grind
 · rename_i h1
   split
   · rename_i h2
     have ht:=ratio_unit (y-b.lo) b.delta hd (by grind) (by grind)
     have h:=ramp_bounds _ ht.1 ht.2
     have ha:=OrderedRing.mul_nonneg (show 0≤b.height by grind) h.1
     have hb:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤b.height by grind)
     grind
   · split
     · grind
     · split
       · rename_i h2
         have ht:=ratio_unit (b.hi-y) b.delta hd (by grind) (by grind)
         have h:=ramp_bounds _ ht.1 ht.2
         have ha:=OrderedRing.mul_nonneg (show 0≤b.height by grind) h.1
         have hb:=OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0≤b.height by grind)
         grind
       · grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem profile_zero_left (b:Bump K)(y:K)(h:y≤b.lo):profile b y=0:=by unfold profile;rw[if_pos h]
theorem profile_zero_right (b:Bump K)(y:K)(h:b.hi<y):profile b y=0:=by
 have hh:=b.lohi;have hd:=b.deltaSmall;have hp:=b.deltaPos
 unfold profile
 rw[if_neg (by grind : ¬y≤b.lo),if_neg (by grind : ¬y≤b.lo+b.delta),if_neg (by grind : ¬y≤b.hi-b.delta),if_neg (by grind : ¬y≤b.hi)]
theorem primitive_bounds_global (b:Bump K)(y:K):0≤antiderivative b y∧antiderivative b y≤b.mass:=by
 have hB:=b.heightPos
 have hm:=b.massPos
 have hd:=b.deltaPos
 have hδ:=b.deltaSmall
 have he:=b.massEq
 have hbd:=OrderedRing.mul_nonneg (show 0≤b.height by grind) (show 0≤b.delta by grind)
 have hlow:=OrderedRing.mul_le_mul_of_nonneg_left (show b.delta/2≤b.hi-b.lo-b.delta by grind) (show 0≤b.height by grind)
 unfold antiderivative
 split
 · grind
 · split
   · rename_i h1 h2
     have ht:=ratio_unit (y-b.lo) b.delta hd (by grind) (by grind)
     have h:=primitive_bounds _ ht.1 ht.2
     have h3:=OrderedRing.mul_nonneg hbd h.1
     have h4:=OrderedRing.mul_le_mul_of_nonneg_left h.2 hbd
     grind
   · split
     · rename_i h1 h2 h3
       have h4:=OrderedRing.mul_nonneg (show 0≤b.height by grind) (show 0≤y-b.lo-b.delta/2 by grind)
       have h5:=OrderedRing.mul_le_mul_of_nonneg_left (show y-b.lo-b.delta/2≤b.hi-b.lo-b.delta by grind) (show 0≤b.height by grind)
       grind
     · split
       · rename_i h1 h2 h3 h4
         have ht:=ratio_unit (b.hi-y) b.delta hd (by grind) (by grind)
         have h:=primitive_bounds _ ht.1 ht.2
         have h3:=OrderedRing.mul_nonneg hbd h.1
         have h4:=OrderedRing.mul_le_mul_of_nonneg_left h.2 hbd
         grind
       · grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem primitive_zero_left (b:Bump K)(y:K)(h:y≤b.lo):antiderivative b y=0:=by unfold antiderivative;rw[if_pos h]
theorem primitive_mass_right (b:Bump K)(y:K)(h:b.hi<y):antiderivative b y=b.mass:=by
 have hh:=b.lohi;have hd:=b.deltaSmall;have hp:=b.deltaPos
 unfold antiderivative
 rw[if_neg (by grind : ¬y≤b.lo),if_neg (by grind : ¬y≤b.lo+b.delta),if_neg (by grind : ¬y≤b.hi-b.delta),if_neg (by grind : ¬y≤b.hi)]

theorem primitive_derivative_identity (t h:K):
 primitive (t+h)-primitive t-h*ramp t=
 h*h*(3*t-3*t*t+(1-2*t)*h-h*h/2):=by unfold primitive ramp;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ramp_derivative_identity (t h:K):
 ramp (t+h)-ramp t-h*(6*t*(1-t))=h*h*(3-6*t-2*h):=by unfold ramp;grind
theorem endpoints :
 primitive (0:K)=0∧primitive (1:K)=1/2∧ramp (0:K)=0∧ramp (1:K)=1∧
 6*(0:K)*(1-0)=0∧6*(1:K)*(1-1)=0:=by unfold primitive ramp;grind

open LayeredPeeling
theorem cell_bumps (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (k:Nat)(j:Fin (P.n k)):
 ∃b:Bump K,cellLeft P k j.val<b.lo∧b.hi<cellLeft P k j.val+P.w k∧
 b.mass=P.eta k*P.eta k*P.w k∧
 ∀z,profile b z≤Theta P sup z*Theta P sup z:=by
 obtain ⟨x,y,a,hx,hxy,hy,ha,hHi,hCap⟩:=all_cells_capacity P sup hMass k j
 have hm:=OrderedRing.mul_pos (OrderedRing.mul_pos (P.etaPos k) (P.etaPos k)) (P.wpos k)
 obtain ⟨b,hlo,hhi,hamp,hmass⟩:=bump_exists x y a _ hxy ha hm hCap
 refine ⟨b,by rw[hlo];exact hx,by rw[hhi];exact hy,hmass,?_⟩
 intro z
 have hΘ:0≤Theta P sup z:=(Theta_bounds P sup z).1
 by_cases h1:z≤x
 · rw[profile_zero_left b z (by rw[hlo];exact h1)]
   exact OrderedRing.mul_nonneg hΘ hΘ
 · by_cases h2:y<z
   · rw[profile_zero_right b z (by rw[hhi];exact h2)]
     exact OrderedRing.mul_nonneg hΘ hΘ
   · have h:=hHi z (by grind) (by grind)
     have hB:profile b z≤a*a:=by have hh:=(profile_bounds b z).2;rw[hamp] at hh;exact hh
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤a by grind)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left h hΘ
     grind

noncomputable def chosenBump (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (k:Nat)(j:Fin (P.n k)):Bump K:=Classical.choose (cell_bumps P sup hMass k j)

theorem chosenBump_spec (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (k:Nat)(j:Fin (P.n k)):
 cellLeft P k j.val<(chosenBump P sup hMass k j).lo∧
 (chosenBump P sup hMass k j).hi<cellLeft P k j.val+P.w k∧
 (chosenBump P sup hMass k j).mass=P.eta k*P.eta k*P.w k∧
 ∀z,profile (chosenBump P sup hMass k j) z≤Theta P sup z*Theta P sup z:=
 Classical.choose_spec (cell_bumps P sup hMass k j)
noncomputable def deviation (P:Params K)(b:Bump K)(k j:Nat)(y:K):K:=
 antiderivative b y-P.eta k*P.eta k*(y-cellLeft P k j)
theorem primitive_buffer (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)
 (k:Nat)(j:Fin (P.n k))(y:K)
 (hy1:cellLeft P k j.val≤y)(hy2:y≤cellLeft P k j.val+P.w k):
 -(P.eta k*P.eta k*P.w k)≤deviation P (chosenBump P sup hMass k j) k j.val y∧
 deviation P (chosenBump P sup hMass k j) k j.val y≤P.eta k*P.eta k*P.w k:=by
 have hB:=chosenBump_spec P sup hMass k j
 have hP:=primitive_bounds_global (chosenBump P sup hMass k j) y
 rw[hB.2.2.1] at hP
 have hη:=OrderedRing.mul_nonneg (show 0≤P.eta k by have:=P.etaPos k;grind) (show 0≤P.eta k by have:=P.etaPos k;grind)
 have h1:=OrderedRing.mul_nonneg hη (show 0≤y-cellLeft P k j.val by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show y-cellLeft P k j.val≤P.w k by grind) hη
 unfold deviation
 grind
theorem primitive_buffer_endpoints (P:Params K)(sup:SupSeq K)
 (hMass:∀k,P.a k*P.a k*P.ell k=4*P.eta k*P.eta k*P.w k)(k:Nat)(j:Fin (P.n k)):
 deviation P (chosenBump P sup hMass k j) k j.val (cellLeft P k j.val)=0∧
 deviation P (chosenBump P sup hMass k j) k j.val (cellLeft P k j.val+P.w k)=0:=by
 have hB:=chosenBump_spec P sup hMass k j
 unfold deviation
 rw[primitive_zero_left _ _ (by grind),primitive_mass_right _ _ hB.2.1,hB.2.2.1]
 grind
end PeelingBump


#print axioms PeelingBump.bump_exists
#print axioms PeelingBump.primitive_derivative_identity
#print axioms PeelingBump.ramp_derivative_identity
#print axioms PeelingBump.cell_bumps
#print axioms PeelingBump.primitive_buffer
#print axioms PeelingBump.primitive_buffer_endpoints

