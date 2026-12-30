import FiniteResetSpeed
namespace PeelingSeries
open Lean.Grind PeelingGridArithmetic FiniteResetSpeed
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
def powN (p:K):Nat→K
 |0=>1
 |n+1=>powN p n*p
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pow_add (p:K)(a b:Nat):powN p (a+b)=powN p a*powN p b:=by
 induction b with
 | zero=>simp[powN];grind
 | succ b ih=>change powN p (a+b)*p=powN p a*(powN p b*p);rw[ih];grind
def geomSum (p:K):Nat→K
 |0=>0
 |n+1=>geomSum p n+(1-p)*powN p n
theorem geom_mass (p:K)(N:Nat):geomSum p N+powN p N=1:=by
 induction N with
 | zero=>simp[geomSum,powN];grind
 | succ n ih=>simp only[geomSum,powN];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shifted_mark_factor (p:K)(k a:Nat): (1-p)*powN p (k+a)=powN p k*((1-p)*powN p a):=by
 rw[pow_add];grind
theorem normalized_rate_step (a b v:K)(e f:K)
    (h1:-e≤a-b∧a-b≤e)(h2:-f≤b-v∧b-v≤f):
    -(e+f)≤a-v∧a-v≤e+f:=by grind
def diffSum (q:Nat→K):Nat→K
 |0=>0
 |n+1=>diffSum q n+(q (n+1)-q n)
theorem telescope (q:Nat→K)(n:Nat):q 0+diffSum q n=q n:=by
 induction n with
 | zero=>simp[diffSum];grind
 | succ n ih=>simp only[diffSum];grind
theorem differences_bound (q:Nat→K)(v:K)(err:Nat→K)(h:∀n,-err n≤q n-v∧q n-v≤err n)(n:Nat):
   -(err (n+1)+err n)≤q (n+1)-q n∧q (n+1)-q n≤err (n+1)+err n:=by
 have h1:=h (n+1)
 have h0:=h n
 grind
theorem reciprocal_bound (a b c err:K)(hc:0<c)(ha:c≤a)(hb:c≤b)(he:0≤err)
    (H:-err≤a-b∧a-b≤err):
    -(err/(c*c))≤a⁻¹-b⁻¹∧a⁻¹-b⁻¹≤err/(c*c):=by
  have pa:0<a:=by grind
  have pb:0<b:=by grind
  have pc:0<c*c:=OrderedRing.mul_pos hc hc
  have pab:0<a*b:=OrderedRing.mul_pos pa pb
  have j1:=OrderedRing.mul_le_mul_of_nonneg_right ha (show 0≤c by grind)
  have j2:=OrderedRing.mul_le_mul_of_nonneg_left hb (show 0≤a by grind)
  have W:c*c≤a*b:=by grind
  have Inv:0<(c*c)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr pc
  have v0:0≤err*(c*c)⁻¹:=OrderedRing.mul_nonneg he (show 0≤(c*c)⁻¹ by grind)
  have J:=OrderedRing.mul_le_mul_of_nonneg_right W v0
  have E:c*c*(err*(c*c)⁻¹)=err:=by grind
  rw[E] at J
  have F:(a*b)*(a⁻¹-b⁻¹)=b-a:=by grind
  constructor
  · apply pos_cancel _ _ (a*b) pab
    rw[F]
    have eq:a*b*(-(err/(c*c)))=-(a*b*(err*(c*c)⁻¹)):=by grind
    rw[eq]
    grind
  · apply pos_cancel _ _ (a*b) pab
    rw[F]
    have eq:a*b*(err/(c*c))=a*b*(err*(c*c)⁻¹):=by grind
    rw[eq]
    grind
end PeelingSeries
#print axioms PeelingSeries.geom_mass
#print axioms PeelingSeries.shifted_mark_factor
#print axioms PeelingSeries.telescope
#print axioms PeelingSeries.differences_bound
#print axioms PeelingSeries.reciprocal_bound
