import Std
namespace KenyonComplexPair
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
structure C (K:Type) where
 re:K
 im:K
variable {K:Type} [Field K]
local instance : NatCast K:=Semiring.natCast
local instance : IntCast K:=Ring.intCast
theorem ext {z w:C K}(hr:z.re=w.re)(hi:z.im=w.im):z=w:=by cases z;cases w;simp_all
instance : Add (C K):=⟨fun z w=>⟨z.re+w.re,z.im+w.im⟩⟩
instance : Mul (C K):=⟨fun z w=>⟨z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re⟩⟩
instance : Neg (C K):=⟨fun z=>⟨-z.re,-z.im⟩⟩
instance : Sub (C K):=⟨fun z w=>z+(-w)⟩
instance : NatCast (C K):=⟨fun n=>⟨(n:K),0⟩⟩
instance (n:Nat):OfNat (C K) n:=⟨⟨(n:K),0⟩⟩
instance : IntCast (C K):=⟨fun n=>⟨(n:K),0⟩⟩
instance : SMul Nat (C K):=⟨fun n z=>(n:C K)*z⟩
instance : SMul Int (C K):=⟨fun n z=>(n:C K)*z⟩
def npow (z:C K):Nat→C K
 |0=>1
 |n+1=>npow z n*z
instance : HPow (C K) Nat (C K):=⟨npow⟩
theorem re_add (z w:C K):(z+w).re=z.re+w.re:=rfl
theorem im_add (z w:C K):(z+w).im=z.im+w.im:=rfl
theorem re_mul (z w:C K):(z*w).re=z.re*w.re-z.im*w.im:=rfl
theorem im_mul (z w:C K):(z*w).im=z.re*w.im+z.im*w.re:=rfl
theorem re_neg (z:C K):(-z).re= -z.re:=rfl
theorem im_neg (z:C K):(-z).im= -z.im:=rfl
theorem re_nat (n:Nat):((n:C K)).re=(n:K):=rfl
theorem im_nat (n:Nat):((n:C K)).im=0:=rfl
theorem re_int (n:Int):((n:C K)).re=(n:K):=rfl
theorem im_int (n:Int):((n:C K)).im=0:=rfl
theorem re_ofNat (n:Nat):(OfNat.ofNat n:C K).re=(n:K):=rfl
theorem im_ofNat (n:Nat):(OfNat.ofNat n:C K).im=0:=rfl
theorem re_zero:(0:C K).re=0:=by change ((0:Nat):K)=0;rw[Semiring.natCast_zero]
theorem re_one:(1:C K).re=1:=by change ((1:Nat):K)=1;rw[←Semiring.ofNat_eq_natCast]
theorem im_zero:(0:C K).im=0:=rfl
theorem im_one:(1:C K).im=0:=rfl
instance : Semiring (C K) where
 add_zero:=by intro z;apply ext <;> simp only[re_add,im_add,re_zero,im_zero] <;> grind
 add_comm:=by intro z w;apply ext <;> simp only[re_add,im_add] <;> grind
 add_assoc:=by intro z w u;apply ext <;> simp only[re_add,im_add] <;> grind
 mul_assoc:=by intro z w u;apply ext <;> simp only[re_mul,im_mul] <;> grind
 mul_one:=by intro z;apply ext <;> simp only[re_mul,im_mul,re_one,im_one] <;> grind
 one_mul:=by intro z;apply ext <;> simp only[re_mul,im_mul,re_one,im_one] <;> grind
 left_distrib:=by intro z w u;apply ext <;> simp only[re_mul,im_mul,re_add,im_add] <;> grind
 right_distrib:=by intro z w u;apply ext <;> simp only[re_mul,im_mul,re_add,im_add] <;> grind
 zero_mul:=by intro z;apply ext <;> simp only[re_mul,im_mul,re_zero,im_zero] <;> grind
 mul_zero:=by intro z;apply ext <;> simp only[re_mul,im_mul,re_zero,im_zero] <;> grind
 pow_zero:=by intro z;rfl
 pow_succ:=by intro z n;rfl
 ofNat_succ:=by
   intro n
   apply ext
   · simp only[re_ofNat,re_add,re_one]
     rw[Semiring.natCast_succ]
   · simp only[im_ofNat,im_add,im_one]
     grind
 ofNat_eq_natCast:=by intro n;rfl
 nsmul_eq_natCast_mul:=by intro n z;rfl
theorem int_ofNat_pair (n:Nat):((n:Int):C K)=(n:C K):=by
 apply ext
 · rw[re_int,re_nat]
   exact (Ring.intCast_ofNat (α:=K) n).trans (Semiring.ofNat_eq_natCast (α:=K) n)
 · rw[im_int,im_nat]
theorem int_neg_pair (n:Int):(((-n:Int):C K))= -(n:C K):=by
 apply ext
 · rw[re_int,re_neg,re_int,Ring.intCast_neg]
 · rw[im_int,im_neg,im_int];grind
instance : Ring (C K) where
 neg_add_cancel:=by intro z;apply ext <;> simp only[re_add,im_add,re_neg,im_neg,re_zero,im_zero] <;> grind
 sub_eq_add_neg:=by intro z w;rfl
 neg_zsmul:=by
   intro i z
   change ((-i:Int):C K)*z= -((i:C K)*z)
   rw[int_neg_pair]
   apply ext <;> simp only[re_mul,im_mul,re_neg,im_neg] <;> grind
 zsmul_natCast_eq_nsmul:=by intro n z;change ((n:Int):C K)*z=(n:C K)*z;rw[int_ofNat_pair]
 intCast_ofNat:=by intro n;exact int_ofNat_pair n
 intCast_neg:=int_neg_pair
instance : CommRing (C K) where
 mul_comm:=by
   intro z w
   apply ext
   · change z.re*w.re-z.im*w.im=w.re*z.re-w.im*z.im
     grind
   · change z.re*w.im+z.im*w.re=w.re*z.im+w.im*z.re
     grind
end KenyonComplexPair
#print axioms KenyonComplexPair.int_neg_pair

