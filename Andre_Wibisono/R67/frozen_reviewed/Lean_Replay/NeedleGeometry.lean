import NeedleGap
namespace NeedleGeometry
open Lean.Grind NeedleGap
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
def powN (a:K):Nat→K
 | 0=>1
 | n+1=>powN a n*a
theorem pow_nonneg (a:K)(ha:0≤a)(n:Nat):0≤powN a n:=by
 induction n with
 | zero=>simp [powN];grind
 | succ n ih=>exact OrderedRing.mul_nonneg ih ha
theorem pow_mono (a b:K)(ha:0≤a)(hab:a≤b)(n:Nat):powN a n≤powN b n:=by
 induction n with
 | zero=>simp[powN]
 | succ n ih=>
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right ih ha
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hab (pow_nonneg b (show 0≤b by grind) n)
   simp only [powN]
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pow_mul (a b:K)(n:Nat):powN (a*b) n=powN a n*powN b n:=by
 induction n with
 | zero=>simp [powN];grind
 | succ n ih=>simp only [powN];rw[ih];grind
theorem bernoulli (u:K)(hu:0≤u)(hu1:u≤1)(n:Nat):1-(n:K)*u≤powN (1-u) n:=by
 induction n with
 | zero=>simp [powN];grind
 | succ n ih=>
   have h:=OrderedRing.mul_le_mul_of_nonneg_right ih (show 0≤1-u by grind)
   have hcast:((n+1:Nat):K)=(n:K)+1:=by grind
   have hnn:0≤(n:K):=by grind
   have hp:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hnn hu) hu
   simp only[powN]
   rw[hcast]
   grind
theorem floor_mass (s m x:K)(k:Nat)(hs:0<s)(hx1:1≤x)(hm:0≤m)(hM:m≤x)
    (hLo:x-1≤m)(hScale:powN (x*s) k=s/3)
    (hMany:(k:K)/x≤1/2):
    s/6≤powN (m*s) k ∧ powN (m*s) k≤s/3:=by
  have hx:0<x:=by grind
  have hi:0<x⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hx
  have hInv:x*x⁻¹=1:=by grind
  have hB:=OrderedRing.mul_le_mul_of_nonneg_right hx1 (show 0≤x⁻¹ by grind)
  have hi1:x⁻¹≤1:=by grind
  have b:=bernoulli x⁻¹ (show 0≤x⁻¹ by grind) hi1 k
  have hLow:1/2≤powN (1-x⁻¹) k:=by grind
  have hPos:0≤(1-x⁻¹)*(x*s):=OrderedRing.mul_nonneg (show 0≤1-x⁻¹ by grind) (show 0≤x*s by
    exact OrderedRing.mul_nonneg (show 0≤x by grind) (show 0≤s by grind))
  have h0:=OrderedRing.mul_le_mul_of_nonneg_right hLo (show 0≤s by grind)
  have e:(1-x⁻¹)*(x*s)=(x-1)*s:=by grind
  have H:=pow_mono ((1-x⁻¹)*(x*s)) (m*s) hPos (by rw[e];exact h0) k
  rw[pow_mul,hScale] at H
  have m1:=OrderedRing.mul_le_mul_of_nonneg_right hLow (show 0≤s/3 by grind)
  have upper:=pow_mono (m*s) (x*s) (OrderedRing.mul_nonneg hm (show 0≤s by grind))
    (OrderedRing.mul_le_mul_of_nonneg_right hM (show 0≤s by grind)) k
  rw[hScale] at upper
  exact ⟨by grind,upper⟩
theorem strip_count (w m k:K)(_hw:0<w)(hm:0<m)(hEnough:2≤w*m/2)
    (hlo:w*m/2-1≤k)(hhi:k≤w*m/2):
    w/4≤k/m∧k/m≤w/2:=by
  have inv:0<m⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hm
  have e:m*m⁻¹=1:=by grind
  have h1:w*m/4≤k:=by grind
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 (show 0≤m⁻¹ by grind)
  have h3:=OrderedRing.mul_le_mul_of_nonneg_right hhi (show 0≤m⁻¹ by grind)
  have E1:w*m/4*m⁻¹=w/4:=by grind
  have E2:w*m/2*m⁻¹=w/2:=by grind
  rw[E1] at h2;rw[E2] at h3
  grind
theorem strip_mass (s w r U:K)(hs:0<s)(hw:0<w)
    (hr:w/4≤r∧r≤w/2)(hU:s/6≤U∧U≤s/3):
    w*s/24≤r*U∧r*U≤w*s/6:=by
  have a:=OrderedRing.mul_le_mul_of_nonneg_right hr.1 (show 0≤U by grind)
  have b:=OrderedRing.mul_le_mul_of_nonneg_left hU.1 (show 0≤w/4 by grind)
  have c:=OrderedRing.mul_le_mul_of_nonneg_right hr.2 (show 0≤U by grind)
  have d:=OrderedRing.mul_le_mul_of_nonneg_left hU.2 (show 0≤w/2 by grind)
  grind
theorem scaled_grid_gap (x y pitch s sig t:K)(hPitch:s≤pitch)(hs:sig/2≤s∧s≤sig)
    (hT:3/10≤t)(hxy:pitch≤y-x)(hSig:0<sig):
    3*sig/20≤(1+t)*y-s/2-((1+t)*x+s/2):=by
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hxy (show 0≤1+t by grind)
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hPitch (show 0≤1+t by grind)
  have h3:=OrderedRing.mul_le_mul_of_nonneg_right hT (show 0≤s by grind)
  grind
end NeedleGeometry
#print axioms NeedleGeometry.bernoulli
#print axioms NeedleGeometry.floor_mass
#print axioms NeedleGeometry.strip_count
#print axioms NeedleGeometry.strip_mass
#print axioms NeedleGeometry.scaled_grid_gap
