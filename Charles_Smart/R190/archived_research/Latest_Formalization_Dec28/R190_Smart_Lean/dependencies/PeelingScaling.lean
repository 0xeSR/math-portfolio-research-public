import PeelingResidual
namespace PeelingScaling
open Lean.Grind PeelingResidual PeelingInterlace
variable {K X:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
theorem scale_bounded (a b z B M:K)(ha:0<a)(hB:0<B)(hM:0≤M)
    (hz:a*B/2≤z)(hhi:b*z≤M)(hlo:-M≤b*z):
    -(2*M/B)≤b*a∧b*a≤2*M/B:=by
  have hzpos:0<z:=by
    have t:=OrderedRing.mul_pos ha hB
    grind
  have iB:0<B⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hB
  have Bnz:B≠0:=by grind
  have H: B*B⁻¹=1:=by grind
  by_cases hb:0≤b
  · have h:=OrderedRing.mul_le_mul_of_nonneg_left hz hb
    have h1: b*a*B≤2*M:=by grind
    have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 (show 0≤B⁻¹ by grind)
    have eq:b*a*B*B⁻¹=b*a:=by grind
    rw [eq] at h2
    have h3:=OrderedRing.mul_nonneg hb (show 0≤a by grind)
    have h4:=OrderedRing.mul_nonneg hM (show 0≤B⁻¹ by grind)
    grind
  · have hb':0≤-b:=by grind
    have h:=OrderedRing.mul_le_mul_of_nonneg_left hz hb'
    have h1: (-b)*a*B≤2*M:=by grind
    have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 (show 0≤B⁻¹ by grind)
    have eq:(-b)*a*B*B⁻¹=(-b)*a:=by grind
    rw [eq] at h2
    have h3:=OrderedRing.mul_nonneg hb' (show 0≤a by grind)
    have h4:=OrderedRing.mul_nonneg hM (show 0≤B⁻¹ by grind)
    grind
theorem product_error (s t u B M e f:K)(hM:0≤M)(he:0≤e)(hf:0≤f)
    (hs:-M≤s∧s≤M)(hB:-M≤B∧B≤M)
    (hu:-e≤u-B∧u-B≤e)(ht:-f≤s-t∧s-t≤f):
    -(M*e+M*f)≤s*u-t*B∧s*u-t*B≤M*e+M*f:=by
  have lem : ∀ x y a b:K,0≤a→0≤b→-a≤x→x≤a→-b≤y→y≤b→-a*b≤x*y∧x*y≤a*b:=by
    intro x y a b ha hb hxa hxb hya hyb
    by_cases hx:0≤x
    · have h1:=OrderedRing.mul_le_mul_of_nonneg_left hya hx
      have h2:=OrderedRing.mul_le_mul_of_nonneg_left hyb hx
      have h3:=OrderedRing.mul_le_mul_of_nonneg_right hxb hb
      grind
    · have hx':0≤-x:=by grind
      have h1:=OrderedRing.mul_le_mul_of_nonneg_left hya hx'
      have h2:=OrderedRing.mul_le_mul_of_nonneg_left hyb hx'
      have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show -x≤a by grind) hb
      grind
  have L:=lem s (u-B) M e hM he hs.1 hs.2 hu.1 hu.2
  have R:=lem B (s-t) M f hM hf hB.1 hB.2 ht.1 ht.2
  grind
theorem quadratic_profile_coefficient (alpha beta power amplitude chi sinVal r:K)
    (hIdentity:power*amplitude*amplitude=chi*chi)
    (hSecond:r=alpha*beta*(1-beta)*power*amplitude*amplitude/2):
    r*sinVal*sinVal=alpha*beta*(1-beta)*chi*chi*sinVal*sinVal/2:=by grind
theorem profile_annulus_independence (P Q:X→K)(x y:X)
    (hPx:0<P x)(hPy:P y=0)(hQy:0<Q y)
    (r s:K)(hSame:∀z,r*P z=s*Q z):
    r=0∧s=0:=by
  have hy:=hSame y
  have hs:s=0:=by
    by_cases h:s=0
    · exact h
    · have hq:s*Q y≠0:=by grind
      grind
  have hx:=hSame x
  have hr:r=0:=by
    by_cases h:r=0
    · exact h
    · have hq:r*P x≠0:=by grind
      grind
  exact ⟨hr,hs⟩
end PeelingScaling
#print axioms PeelingScaling.scale_bounded
#print axioms PeelingScaling.product_error
#print axioms PeelingScaling.quadratic_profile_coefficient
#print axioms PeelingScaling.profile_annulus_independence
