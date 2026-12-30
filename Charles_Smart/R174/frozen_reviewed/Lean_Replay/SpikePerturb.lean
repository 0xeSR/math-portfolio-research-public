import SpikePrincipal
namespace SpikePerturb
open Lean.Grind SpikeDiscrete SpikeCluster SpikePrincipal
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def sq (x:K):K:=x*x
def cb (x:K):K:=x*x*x
theorem sq_nonneg (x:K):0≤sq x:=by
 unfold sq
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have h1:=OrderedRing.mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind);grind
theorem square_mono (a b:K)(ha:0≤a)(h:a≤b):sq a≤sq b:=by
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h ha
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤b by grind)
 unfold sq;grind
theorem cube_mono_strict (a b:K)(ha:0≤a)(h:a<b):cb a<cb b:=by
 have hb:0<b:=by grind
 have h1:=OrderedRing.mul_lt_mul_of_pos_left h hb
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show a≤b by grind) ha
 have h3: a*a<b*b:=by grind
 have h4:=OrderedRing.mul_lt_mul_of_pos_right h3 hb
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left (show a≤b by grind) (show 0≤a*a from sq_nonneg a)
 unfold cb;grind
-- Ratio of the transverse bump gradient to |y|^(1/3) is uniformly small:
-- t=|y|^(1/3), z=tau^(1/3), |b|≤min(t^3,tau).
theorem scaled_vertical_small (t z b:K)(ht:0<t)(_hz:0<z)
 (h1: -cb t≤b∧b≤cb t)(h2: -cb z≤b∧b≤cb z):
 -sq z≤b/t∧b/t≤sq z:=by
 have htInv:0<t⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ht
 have hCan:t*t⁻¹=1:=Field.mul_inv_cancel (by grind)
 by_cases he:t≤z
 · have hS:=square_mono t z (by grind) he
   have hL:=OrderedRing.mul_le_mul_of_nonneg_right h1.1 (show 0≤t⁻¹ by grind)
   have hU:=OrderedRing.mul_le_mul_of_nonneg_right h1.2 (show 0≤t⁻¹ by grind)
   
   have hEq:cb t*t⁻¹=sq t:=by unfold cb sq;grind
   have hEq2:(-cb t)*t⁻¹= -sq t:=by unfold cb sq;grind
   rw[hEq2] at hL
   rw[hEq] at hU
   rw[Field.div_eq_mul_inv]
   grind
 · have hS:=sq_nonneg z
   have hL:=OrderedRing.mul_le_mul_of_nonneg_right h2.1 (show 0≤t⁻¹ by grind)
   have hU:=OrderedRing.mul_le_mul_of_nonneg_right h2.2 (show 0≤t⁻¹ by grind)
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left (show z≤t by grind) hS
   have h4:=OrderedRing.mul_le_mul_of_nonneg_right h3 (show 0≤t⁻¹ by grind)
   have hEq:sq z*t*t⁻¹=sq z:=by grind
   rw[hEq] at h4
   have heq: sq z*z=cb z:=rfl
   rw[heq] at h4
   rw[Field.div_eq_mul_inv]
   grind
def Rayleigh (a b c p q:K):K:=(a*p*p+2*b*p*q+c*q*q)/(p*p+q*q)
def ScaledRayleigh (a b H p v t:K):K:=(a*p*p+2*b*t*p*v+H*v*v)/(p*p+t*t*v*v)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scaled_identity (a b H p v t:K)(ht:t≠0):
 Rayleigh a b (H/(t*t)) p (t*v)=ScaledRayleigh a b H p v t:=by
 have hCan:(t*t)*(t*t)⁻¹=1:=Field.mul_inv_cancel (by grind)
 unfold Rayleigh ScaledRayleigh
 grind
theorem axis_limit_identity (A B p:K)(hp:p≠0):
 ScaledRayleigh A 0 ((4/9)*B) p ((4/3)*B) 0=A+(64/81)*B*B*B/(p*p):=by
 have hc:(p*p)*(p*p)⁻¹=1:=Field.mul_inv_cancel (by grind)
 unfold ScaledRayleigh
 grind
theorem axis_isotropic_shift (A B p η:K)(hp:p≠0):
 ScaledRayleigh (A-η) 0 ((4/9)*B) p ((4/3)*B) 0=ScaledRayleigh A 0 ((4/9)*B) p ((4/3)*B) 0-η:=by
 rw[axis_limit_identity _ _ _ hp,axis_limit_identity _ _ _ hp]
 grind
theorem regular_isotropic_shift (a b c p q η:K)(h:p*p+q*q≠0):
 Rayleigh (a-η) b (c-η) p q=Rayleigh a b c p q-η:=by
 have hc:(p*p+q*q)*(p*p+q*q)⁻¹=1:=Field.mul_inv_cancel h
 unfold Rayleigh
 grind
-- A radial bump has eigenvalues omega'' and omega'/r: literal unit direction contraction.
theorem unit_pair_weights (p q e f:K)(hp:p*p+q*q=1)(he:e*e+f*f=1):
 0≤sq (p*e+q*f)∧sq (p*e+q*f)≤1:=by
 have h:=sq_nonneg (p*f-q*e)
 have h0:=sq_nonneg (p*e+q*f)
 have h1:sq (p*e+q*f)+sq (p*f-q*e)=1:=by unfold sq;grind
 grind
theorem radial_hessian_bound (p q e f α β lo hi:K)
 (hp:p*p+q*q=1)(he:e*e+f*f=1)(ha:lo≤α∧α≤hi)(hb:lo≤β∧β≤hi):
 lo≤β+(α-β)*sq (p*e+q*f)∧β+(α-β)*sq (p*e+q*f)≤hi:=by
 let w:=sq (p*e+q*f)
 have hW:=unit_pair_weights p q e f hp he
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right ha.1 hW.1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hb.1 (show 0≤1-w by grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right ha.2 hW.1
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right hb.2 (show 0≤1-w by grind)
 change lo≤β+(α-β)*w∧β+(α-β)*w≤hi
 grind
theorem bump_operator_bounds (p q e f h1 h2 η θ:K)
 (hp:p*p+q*q=1)(he:e*e+f*f=1)(hη:0<η)(hη1:η≤1)(hθ:0<θ)
 (hA: -θ/2≤h1∧h1≤1)(hB:0≤h2∧h2≤1):
 -θ/2≤η*(h2+(h1-h2)*sq (p*e+q*f))∧η*(h2+(h1-h2)*sq (p*e+q*f))≤η:=by
 have hh:=radial_hessian_bound p q e f h1 h2 (-θ/2) 1 hp he hA (by grind)
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hh.1 (show 0≤η by grind)
 have hm2:=OrderedRing.mul_le_mul_of_nonneg_left hh.2 (show 0≤η by grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right hη1 (show 0≤θ/2 by grind)
 grind
theorem perturb_budget (f oldChange bumpChange θ η:K)(hθ:0<θ)(_hη:0<η)(hθ2:θ<η)
 (hOld: -θ/2≤oldChange∧oldChange≤θ/2)(hB: -θ/2≤bumpChange∧bumpChange≤η):
 f-θ≤f+oldChange+bumpChange∧f+oldChange+bumpChange≤f+2*η:=by grind
end SpikePerturb
#print axioms SpikePerturb.scaled_vertical_small
#print axioms SpikePerturb.scaled_identity
#print axioms SpikePerturb.axis_limit_identity
#print axioms SpikePerturb.axis_isotropic_shift
#print axioms SpikePerturb.regular_isotropic_shift
#print axioms SpikePerturb.bump_operator_bounds
#print axioms SpikePerturb.perturb_budget

