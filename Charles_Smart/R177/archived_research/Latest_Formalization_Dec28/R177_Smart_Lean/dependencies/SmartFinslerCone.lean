import SmartFinsler
namespace SmartFinslerCone
open Lean.Grind SmartFinsler
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def ConeSupport {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(s M:K):Prop :=
 (∀p r,D p r→dot p z+r*s≤M)∧∃p r,D p r∧dot p z+r*s=M
def SliceMax {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(r c:K):Prop :=
 (∀p,D p r→dot p z≤c)∧∃p,D p r∧dot p z=c
theorem cone_slice_lower {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(C:K)
 (hc:SliceMax D z 1 C)(s M:K)(hM:ConeSupport D z s M):C≤M-s:=by
 obtain ⟨p,hp,hv⟩:=hc.2
 have hh:=hM.1 p 1 hp
 grind
theorem cone_slice_attain {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(C β M:K)
 (hc:SliceMax D z 1 C)(hs:∀p r,D p r→dot p z≤C+β*(r-1))
 (hM:ConeSupport D z (-β) M):M-(-β)=C:=by
 have hlo:=cone_slice_lower D z C hc (-β) M hM
 obtain ⟨p,r,hp,hp'⟩:=hM.2
 have hh:=hs p r hp
 grind
theorem cone_infimum {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(C:K)
 (F:K→K)(hc:SliceMax D z 1 C)(hF:∀s,ConeSupport D z s (F s))
 (hs:∃β,∀p r,D p r→dot p z≤C+β*(r-1)):
 (∀s,C≤F s-s)∧∃s,F s-s=C:=by
 refine ⟨fun s=>cone_slice_lower D z C hc s (F s) (hF s),?_⟩
 obtain ⟨β,hβ⟩:=hs
 exact ⟨-β,cone_slice_attain D z C β (F (-β)) hc hβ (hF (-β))⟩
theorem cone_coercive {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(c:K)
 (hplus:D zeroV (1+c))(hminus:D zeroV (1-c))(s M:K)(hM:ConeSupport D z s M):
 c*s≤M-s∧-(c*s)≤M-s:=by
 have hp:=hM.1 zeroV (1+c) hplus
 have hm:=hM.1 zeroV (1-c) hminus
 have hz:dot (zeroV:V (K:=K) n) z=0:=by
   unfold dot zeroV
   have he:(fun i=>(0:K)*z i)=fun _=>0:=by funext i;grind
   rw[he,sum_zero]
 rw[hz] at hp hm
 grind
def ConvexLiftSet {n:Nat}(D:V (K:=K) n→K→Prop):Prop:=
 ∀p q r s θ,0≤θ→θ≤1→D p r→D q s→D (lin θ p q) (θ*r+(1-θ)*s)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_lin_left {n:Nat}(p q z:V (K:=K) n)(a:K):dot (lin a p q) z=a*dot p z+(1-a)*dot q z:=by
 unfold dot lin
 have h:(fun i=>(a*p i+(1-a)*q i)*z i)=(fun i=>a*(p i*z i)+(1-a)*(q i*z i)):=by funext i;grind
 rw[h,sum_add,sum_scale,sum_scale]
theorem support_slope_order {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(C:K)
 (hD:ConvexLiftSet D)(hc:SliceMax D z 1 C)
 (p q:V (K:=K) n)(r s:K)(hr:1<r)(hs:s<1)(hp:D p r)(hq:D q s):
 (dot p z-C)*(1-s)≤(C-dot q z)*(r-1):=by
 let θ:K:=(1-s)*(r-s)⁻¹
 have hdist:0<r-s:=by grind
 have hi:0≤(r-s)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hθ:0≤θ:=OrderedRing.mul_nonneg (by grind) hi
 have hθ':θ≤1:=by
   unfold θ
   have h2:1-s≤r-s:=by grind
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right h2 hi
   have h4:(r-s)*(r-s)⁻¹=1:=by apply Field.mul_inv_cancel;grind
   grind
 have he:θ*r+(1-θ)*s=1:=by
   unfold θ
   have h4:(r-s)*(r-s)⁻¹=1:=by apply Field.mul_inv_cancel;grind
   grind
 have hd:=hD p q r s θ hθ hθ' hp hq
 rw[he] at hd
 have hb:=hc.1 _ hd
 rw[dot_lin_left] at hb
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hb (show 0≤r-s by grind)
 have hm':θ*(r-s)=1-s:=by
   unfold θ
   have h4:(r-s)*(r-s)⁻¹=1:=by apply Field.mul_inv_cancel;grind
   grind
 have hm'':(1-θ)*(r-s)=r-1:=by grind
 have heq:(θ*dot p z+(1-θ)*dot q z)*(r-s)=(θ*(r-s))*dot p z+((1-θ)*(r-s))*dot q z:=by grind
 rw[heq,hm',hm''] at hm
 have heq':(dot p z-C)*(1-s)-(C-dot q z)*(r-1)=(1-s)*dot p z+(r-1)*dot q z-C*(r-s):=by grind
 have hdiff:(1-s)*dot p z+(r-1)*dot q z-C*(r-s)≤0:=by grind
 grind
def IsLUB (S:K→Prop)(m:K):Prop := (∀x,S x→x≤m)∧∀u,(∀x,S x→x≤u)→m≤u
theorem support_slope_exists {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(C:K)
 (hD:ConvexLiftSet D)(hc:SliceMax D z 1 C)
 (hu:∃p r,D p r∧1<r)(hl:∃p r,D p r∧r<1)
 (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m):
 ∃β,∀p r,D p r→dot p z≤C+β*(r-1):=by
 let S:K→Prop:=fun x=>∃p r,D p r∧1<r∧x=(dot p z-C)*(r-1)⁻¹
 have hne:∃x,S x:=by obtain ⟨p,r,hp,hr⟩:=hu;exact ⟨_,p,r,hp,hr,rfl⟩
 have hupper:∀q s,D q s→s<1→∀x,S x→x≤(C-dot q z)*(1-s)⁻¹:=by
   intro q s hq hs x hx
   obtain ⟨p,r,hp,hr,rfl⟩:=hx
   have hp1:0<r-1:=by grind
   have hs1:0<1-s:=by grind
   have hh:=support_slope_order D z C hD hc p q r s hr hs hp hq
   apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hs1).2
   apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp1).1
   have h1:(dot p z-C)*(r-1)⁻¹*(1-s)*(r-1)=(dot p z-C)*(1-s):=by
     have h2:(r-1)*(r-1)⁻¹=1:=Field.mul_inv_cancel (by grind)
     grind
   rw[h1]
   grind
 have hub:∃u,∀x,S x→x≤u:=by obtain ⟨q,s,hq,hs⟩:=hl;exact ⟨_,hupper q s hq hs⟩
 obtain ⟨β,hβ⟩:=hcomplete S hne hub
 refine ⟨β,?_⟩
 intro p r hp
 by_cases hr:1<r
 · have hh:=hβ.1 _ ⟨p,r,hp,hr,rfl⟩
   have hpos:0<r-1:=by grind
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right hh (show 0≤r-1 by grind)
   have he:(dot p z-C)*(r-1)⁻¹*(r-1)=dot p z-C:=by
     have h1:(r-1)*(r-1)⁻¹=1:=Field.mul_inv_cancel (by grind)
     grind
   rw[he] at hm
   grind
 · by_cases he:r=1
   · subst r;have hh:=hc.1 p hp;grind
   · have hs:r<1:=by grind
     have hpos:0<1-r:=by grind
     have hh:=hβ.2 _ (hupper p r hp hs)
     have hm:β*(1-r)≤C-dot p z:=(Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hpos).1 hh
     have heq:β*(1-r)=-(β*(r-1)):=by grind
     rw[heq] at hm
     grind
theorem cone_infimum_complete {n:Nat}(D:V (K:=K) n→K→Prop)(z:V (K:=K) n)(C:K)
 (F:K→K)(hc:SliceMax D z 1 C)(hF:∀s,ConeSupport D z s (F s))
 (hD:ConvexLiftSet D)(hu:∃p r,D p r∧1<r)(hl:∃p r,D p r∧r<1)
 (hcomplete:∀S:K→Prop,(∃x,S x)→(∃u,∀x,S x→x≤u)→∃m,IsLUB S m):
 (∀s,C≤F s-s)∧∃s,F s-s=C:=
 cone_infimum D z C F hc hF (support_slope_exists D z C hD hc hu hl hcomplete)
end SmartFinslerCone
#print axioms SmartFinslerCone.cone_slice_lower
#print axioms SmartFinslerCone.cone_slice_attain
#print axioms SmartFinslerCone.cone_infimum
#print axioms SmartFinslerCone.cone_coercive
#print axioms SmartFinslerCone.dot_lin_left
#print axioms SmartFinslerCone.support_slope_order
#print axioms SmartFinslerCone.support_slope_exists
#print axioms SmartFinslerCone.cone_infimum_complete
