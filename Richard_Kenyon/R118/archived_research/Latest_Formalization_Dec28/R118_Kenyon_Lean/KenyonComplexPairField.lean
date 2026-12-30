import KenyonComplexPair
import KenyonPositiveComplexClass
namespace KenyonComplexPair
open Lean.Grind KenyonComplexCompact
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sqNorm (z:C K):K:=z.re*z.re+z.im*z.im
instance : Inv (C K):=⟨fun z=>⟨z.re*(sqNorm z)⁻¹,-(z.im*(sqNorm z)⁻¹)⟩⟩
instance : Div (C K):=⟨fun z w=>z*w⁻¹⟩
theorem sq_nonneg_pair (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hp:0≤ -x:=by grind
   have hh:=OrderedRing.mul_nonneg hp hp
   grind
theorem sq_pos_pair (x:K)(hx:x≠0):0<x*x:=by
 by_cases h:0<x
 · exact OrderedRing.mul_pos h h
 · have hp:0< -x:=by grind
   have hh:=OrderedRing.mul_pos hp hp
   grind
theorem pair_ne_zero_coords (z:C K)(hz:z≠0):z.re≠0∨z.im≠0:=by
 by_cases hr:z.re=0
 · right
   intro hi
   apply hz
   apply ext
   · rw[re_zero];exact hr
   · rw[im_zero];exact hi
 · exact Or.inl hr
theorem sqNorm_pos (z:C K)(hz:z≠0):0<sqNorm z:=by
 unfold sqNorm
 rcases pair_ne_zero_coords z hz with hr|hi
 · have h1:=sq_pos_pair _ hr
   have h2:=sq_nonneg_pair z.im
   grind
 · have h1:=sq_pos_pair _ hi
   have h2:=sq_nonneg_pair z.re
   grind
theorem pair_zero_ne_one:(0:C K)≠1:=by
 intro h
 have hh:=congrArg C.re h
 rw[re_zero,re_one] at hh
 exact Field.zero_ne_one hh
theorem pair_inv_zero:(0:C K)⁻¹=0:=by
 apply ext
 · change (0:C K).re*(sqNorm (0:C K))⁻¹=(0:C K).re
   rw[re_zero]
   grind
 · change -((0:C K).im*(sqNorm (0:C K))⁻¹)=(0:C K).im
   rw[im_zero]
   grind
theorem pair_inv_one:(1:C K)⁻¹=1:=by
 have h:sqNorm (1:C K)=1:=by unfold sqNorm;rw[re_one,im_one];grind
 apply ext
 · change (1:C K).re*(sqNorm (1:C K))⁻¹=(1:C K).re
   rw[h,re_one]
   grind
 · change -((1:C K).im*(sqNorm (1:C K))⁻¹)=(1:C K).im
   rw[h,im_one]
   grind
theorem pair_mul_inv (z:C K)(hz:z≠0):z*z⁻¹=1:=by
 have hn: sqNorm z≠0:=by have h:=sqNorm_pos z hz;grind
 have hc:sqNorm z*(sqNorm z)⁻¹=1:=Field.mul_inv_cancel hn
 apply ext
 · change z.re*(z.re*(sqNorm z)⁻¹)-z.im*(-(z.im*(sqNorm z)⁻¹))=(1:C K).re
   rw[re_one]
   have he:z.re*(z.re*(sqNorm z)⁻¹)-z.im*(-(z.im*(sqNorm z)⁻¹))=sqNorm z*(sqNorm z)⁻¹:=by
     unfold sqNorm
     grind
   rw[he,hc]
 · change z.re*(-(z.im*(sqNorm z)⁻¹))+z.im*(z.re*(sqNorm z)⁻¹)=(1:C K).im
   rw[im_one]
   grind
theorem pair_inv_inv (z:C K):(z⁻¹)⁻¹=z:=by
 by_cases hz:z=0
 · subst z
   rw[pair_inv_zero,pair_inv_zero]
 · have h1:=pair_mul_inv z hz
   have hinv:z⁻¹≠0:=by
     intro he
     rw[he,Semiring.mul_zero] at h1
     exact pair_zero_ne_one h1
   have h2:=pair_mul_inv z⁻¹ hinv
   calc
     (z⁻¹)⁻¹=1*(z⁻¹)⁻¹:=by rw[Semiring.one_mul]
     _=(z*z⁻¹)*(z⁻¹)⁻¹:=by rw[h1]
     _=z*(z⁻¹*(z⁻¹)⁻¹):=by rw[Semiring.mul_assoc]
     _=z:=by rw[h2,Semiring.mul_one]
def zpow (z:C K):Int→C K
 |Int.ofNat n=>npow z n
 |Int.negSucc n=>(npow z (n+1))⁻¹
instance : HPow (C K) Int (C K):=⟨zpow⟩
theorem pair_zpow_neg (z:C K)(n:Int):z^(-n)=(z^n)⁻¹:=by
 cases n with
 |ofNat n=>
   cases n with
   |zero=>change (1:C K)=(1:C K)⁻¹;exact pair_inv_one.symm
   |succ n=>rfl
 |negSucc n=>
   change npow z (n+1)=((npow z (n+1))⁻¹)⁻¹
   exact (pair_inv_inv _).symm
instance : Field (C K) where
 div_eq_mul_inv:=by intro z w;rfl
 zero_ne_one:=pair_zero_ne_one
 inv_zero:=pair_inv_zero
 mul_inv_cancel:=fun {z} h=>pair_mul_inv z h
 zpow_zero:=by intro z;rfl
 zpow_succ:=by intro z n;rfl
 zpow_neg:=pair_zpow_neg
def coords : Coords K (C K) where
 re:=C.re
 im:=C.im
 ofParts:=C.mk
 re_mk:=by intro a b;rfl
 im_mk:=by intro a b;rfl
 decompose:=by intro z;cases z;rfl
 zero_re:=re_zero
 zero_im:=im_zero
 one_re:=re_one
 one_im:=im_one
 add_re:=re_add
 add_im:=im_add
 mul_re:=re_mul
 mul_im:=im_mul
end KenyonComplexPair
#print axioms KenyonComplexPair.pair_mul_inv
#print axioms KenyonComplexPair.coords

