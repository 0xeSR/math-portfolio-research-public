
import R141UniformWetUpper
import R141MarkedEmptyEvents
namespace R141PositiveRoots
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141WetUpper R141HullContinuity SmartRealCompactness SmartSupConvolution R141MarkedEmptiness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_add (x:K)(a b:Nat):power x (a+b)=power x a*power x b:=by
 induction b with
 |zero=>simp only[Nat.add_zero,power];grind
 |succ b ih=>
   rw[show a+(b+1)=a+b+1 by omega]
   simp only[power,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_iterate (x:K)(a b:Nat):power (power x a) b=power x (a*b):=by
 induction b with
 |zero=>rw[Nat.mul_zero];rfl
 |succ b ih=>
   change power x a*power (power x a) b=power x (a*(b+1))
   rw[ih,Nat.mul_succ,power_add]
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem power_inverse (x:K)(hx:x≠0)(n:Nat):power x⁻¹ n=(power x n)⁻¹:=by
 have h:=power_product x x⁻¹ n
 have e:x*x⁻¹=1:=Field.mul_inv_cancel hx
 rw[e,power_one] at h
 have hn:power x n≠0:=by intro hz;rw[hz] at h;grind
 grind
theorem power_strict (x y:K)(hx:0<x)(hxy:x<y)(n:Nat)(hn:0<n):power x n<power y n:=by
 cases n with
 |zero=>omega
 |succ n=>
   have hxp:=power_positive x hx n
   have h1:=OrderedRing.mul_lt_mul_of_pos_right hxy hxp
   have h2:=power_monotone x y (by grind) (by grind) n
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤y by grind)
   change x*power x n<y*power y n
   grind
theorem positive_power_root_exists (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x:K)(hx:0<x):
 ∃r:K,0<r∧power r n=x:=by
 by_cases h:x≤1
 · obtain ⟨u,hu,_,he⟩:=unit_positive_root sup n hn x hx h
   exact ⟨u,hu,he⟩
 · have hi:0<x⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hx
   have hxi:x⁻¹≤1:=by
     have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤x by grind) (by grind :0≤x⁻¹)
     have hn:x≠0:=by grind
     grind
   obtain ⟨u,hu,_,he⟩:=unit_positive_root sup n hn x⁻¹ hi hxi
   refine ⟨u⁻¹,Field.IsOrdered.inv_pos_iff.mpr hu,?_⟩
   rw[power_inverse u (by grind),he]
   grind
theorem positive_power_root_unique (n:Nat)(hn:0<n)(x y:K)(hx:0<x)(hy:0<y)(he:power x n=power y n):x=y:=by
 by_cases h:x=y
 · exact h
 · by_cases hxy:x<y
   · have h1:=power_strict x y hx hxy n hn
     grind
   · have h2:=power_strict y x hy (by grind) n hn
     grind
noncomputable def posRoot (sup:SupExists (K:=K))(n:Nat)(x:K):K:=open Classical in
 if h:0<n∧0<x then Classical.choose (positive_power_root_exists sup n h.1 x h.2) else 0
theorem root_spec (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x:K)(hx:0<x):
 0<posRoot sup n x∧power (posRoot sup n x) n=x:=by
 unfold posRoot
 rw[dif_pos (show 0<n∧0<x from ⟨hn,hx⟩)]
 exact Classical.choose_spec (positive_power_root_exists sup n hn x hx)
theorem root_eq (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x y:K)(hy:0<y)(h:power y n=x):
 posRoot sup n x=y:=by
 have hx:0<x:=by rw[←h];exact power_positive y hy n
 have hR:=root_spec sup n hn x hx
 exact positive_power_root_unique n hn _ _ hR.1 hy (hR.2.trans h.symm)
theorem root_mono (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x y:K)(hx:0<x)(hxy:x≤y):
 posRoot sup n x≤posRoot sup n y:=by
 have hX:=root_spec sup n hn x hx
 have hY:=root_spec sup n hn y (by grind)
 by_cases h:posRoot sup n x≤posRoot sup n y
 · exact h
 · have hh:=power_strict _ _ hY.1 (show posRoot sup n y<posRoot sup n x by grind) n hn
   rw[hY.2,hX.2] at hh
   grind
theorem root_mul (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x y:K)(hx:0<x)(hy:0<y):
 posRoot sup n (x*y)=posRoot sup n x*posRoot sup n y:=by
 have hX:=root_spec sup n hn x hx
 have hY:=root_spec sup n hn y hy
 apply root_eq sup n hn _ _ (OrderedRing.mul_pos hX.1 hY.1)
 rw[power_product,hX.2,hY.2]
theorem root_inverse (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x:K)(hx:0<x):
 posRoot sup n x⁻¹=(posRoot sup n x)⁻¹:=by
 have hX:=root_spec sup n hn x hx
 apply root_eq sup n hn _ _ (Field.IsOrdered.inv_pos_iff.mpr hX.1)
 rw[power_inverse _ (by grind),hX.2]
theorem root_power (sup:SupExists (K:=K))(n:Nat)(hn:0<n)(x:K)(hx:0<x)(a:Nat):
 posRoot sup n (power x a)=power (posRoot sup n x) a:=by
 have hX:=root_spec sup n hn x hx
 apply root_eq sup n hn _ _ (power_positive _ hX.1 _)
 rw[power_iterate,Nat.mul_comm a n,←power_iterate,hX.2]
theorem power_root_reduce (sup:SupExists (K:=K))(n a:Nat)(hn:0<n)(ha:0<a)(x:K)(hx:0<x):
 power (posRoot sup (n*a) x) a=posRoot sup n x:=by
 have hna:0<n*a:=Nat.mul_pos hn ha
 have hX:=root_spec sup (n*a) hna x hx
 symm
 apply root_eq sup n hn _ _ (power_positive _ hX.1 _)
 rw[power_iterate,Nat.mul_comm a n,hX.2]
end R141PositiveRoots
#print axioms R141PositiveRoots.positive_power_root_exists
#print axioms R141PositiveRoots.root_mul
#print axioms R141PositiveRoots.power_root_reduce

namespace R141PositiveRoots
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141WetUpper R141HullContinuity SmartRealCompactness SmartSupConvolution R141MarkedEmptiness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem power_index_antitone (x:K)(hx:0<x)(hx1:x≤1)(m n:Nat)(hm:m≤n):power x n≤power x m:=by
 have hP:∀k,power x k≤1:=by
   intro k;induction k with
   |zero=>unfold power;grind
   |succ k ih=>
     have h:=OrderedRing.mul_le_mul_of_nonneg_left ih (show 0≤x by grind)
     unfold power;grind
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
 rw[power_add]
 have h:=OrderedRing.mul_le_mul_of_nonneg_left (hP k) (show 0≤power x m by exact Std.le_of_lt (power_positive x hx m))
 grind
theorem bernoulli_power_lower (x:K)(hx:1≤x)(n:Nat):1+(n:K)*(x-1)≤power x n:=by
 induction n with
 |zero=>unfold power;grind
 |succ n ih=>
   have h:=OrderedRing.mul_le_mul_of_nonneg_left ih (show 0≤x by grind)
   have hN:0≤(n:K):=R141AdmissibleCoupling.nat_nonneg n
   have hMul:=OrderedRing.mul_nonneg hN (show 0≤(x-1)*(x-1) by exact OrderedRing.mul_nonneg (by grind) (by grind))
   unfold power
   have hcast:((n+1:Nat):K)=(n:K)+1:=by grind
   rw[hcast];grind
theorem geometric_decay_exists (sup:SupExists (K:=K))(r:K)(hr:0<r)(hr1:r<1)(x:K)(hx:0<x):
 ∃n:Nat,power r n<x:=by
 have hrI:0<r⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hr
 have hrN:r≠0:=by grind
 have hR1:1<r⁻¹:=by
   have h:=OrderedRing.mul_lt_mul_of_pos_right hr1 hrI
   grind
 let t:=r⁻¹-1
 have ht:0<t:=by unfold t;grind
 have htI:0<t⁻¹:=Field.IsOrdered.inv_pos_iff.mpr ht
 have hxI:0<x⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hx
 obtain ⟨n,hn⟩:=arch_from_sup sup (x⁻¹*t⁻¹)
 have hnT:=OrderedRing.mul_lt_mul_of_pos_right hn ht
 have htN:t≠0:=by grind
 have he:x⁻¹*t⁻¹*t=x⁻¹:=by grind
 rw[he] at hnT
 have hP:=bernoulli_power_lower r⁻¹ (by grind) n
 have hR:0<power r n:=power_positive r hr n
 have hInv:power r⁻¹ n=(power r n)⁻¹:=power_inverse r hrN n
 rw[hInv] at hP
 change 1+(n:K)*t≤(power r n)⁻¹ at hP
 have hL:x⁻¹<(power r n)⁻¹:=by grind
 have hM:=OrderedRing.mul_lt_mul_of_pos_right hL (OrderedRing.mul_pos hx hR)
 have hxN:x≠0:=by grind
 have hrPN:power r n≠0:=by grind
 have e1:x⁻¹*(x*power r n)=power r n:=by grind
 have e2:(power r n)⁻¹*(x*power r n)=x:=by grind
 rw[e1,e2] at hM
 exact ⟨n,hM⟩
theorem geometric_bin (sup:SupExists (K:=K))(r x:K)(hr:0<r)(hr1:r<1)(hx:0<x)(hx1:x≤1):
 ∃i:Nat,power r (i+1)<x∧x≤power r i:=by
 obtain ⟨n,hn⟩:=geometric_decay_exists sup r hr hr1 x hx
 induction n with
 |zero=>unfold power at hn;grind
 |succ n ih=>
   by_cases h:x≤power r n
   · exact ⟨n,hn,h⟩
   · exact ih (by grind)
end R141PositiveRoots
#print axioms R141PositiveRoots.geometric_bin

namespace R141PositiveRoots
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141WetUpper R141HullContinuity SmartRealCompactness SmartSupConvolution R141MarkedEmptiness R141Dyadic
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def denom (d:Nat):Nat:=4^d
theorem denom_pos (d:Nat):0<denom d:=by unfold denom;exact Nat.pow_pos (by omega)
theorem denom_lower (d:Nat)(hd:0<d):4*d≤denom d:=by
 induction d with
 |zero=>omega
 |succ n ih=>
   by_cases hn:n=0
   · subst n;decide
   · have h:=ih (by omega)
     unfold denom at h ⊢
     rw[Nat.pow_succ]
     omega
def coarseScale (d i:Nat):K:=power (2:K)⁻¹ (d*denom d*i)
theorem coarse_positive (d i:Nat):0<(coarseScale d i:K):=by unfold coarseScale;exact power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
theorem coarse_bin (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(x:K)(hx:0<x)(hx1:x≤1):
 ∃i:Nat,coarseScale d (i+1)<x∧x≤coarseScale d i:=by
 let r:=power (2:K)⁻¹ (d*denom d)
 have hp:0<d*denom d:=Nat.mul_pos hd (denom_pos d)
 have hr:0<r:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have h1:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hhalf:(2:K)⁻¹<1:=by grind
 have hIdx:=power_index_antitone ((2:K)⁻¹) h1 (by grind) 1 (d*denom d) (by omega)
 have hr1:r<1:=by
   change power (2:K)⁻¹ (d*denom d)≤power (2:K)⁻¹ 1 at hIdx
   simp only[power] at hIdx
   unfold r;grind
 obtain ⟨i,hi,hj⟩:=geometric_bin sup r x hr hr1 hx hx1
 have hEq:∀j,power r j=coarseScale d j:=by intro j;unfold r coarseScale;rw[power_iterate]
 rw[hEq] at hi
 rw[hEq] at hj
 exact ⟨i,hi,hj⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coarse_product (d i j:Nat):
 coarseScale (K:=K) d i*coarseScale d j=power (2:K)⁻¹ (d*denom d*(i+j)):=by
 unfold coarseScale
 rw[Nat.mul_add,power_add]
theorem coarse_root_dimension (sup:SupExists (K:=K))(d i j:Nat)(hd:0<d):
 posRoot sup d (coarseScale d i*coarseScale d j)=power (2:K)⁻¹ (denom d*(i+j)):=by
 apply root_eq sup d hd _ _ (R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _)
 rw[power_iterate,coarse_product]
 have h:(denom d*(i+j))*d=d*denom d*(i+j):=by
   rw[Nat.mul_comm (denom d*(i+j)) d,Nat.mul_assoc]
 rw[h]
theorem coarse_root_weight (sup:SupExists (K:=K))(d i j:Nat):
 posRoot sup (denom d) (coarseScale d i*coarseScale d j)=power (2:K)⁻¹ (d*(i+j)):=by
 apply root_eq sup (denom d) (denom_pos d) _ _ (R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _)
 rw[power_iterate,coarse_product]
 have h:(d*(i+j))*denom d=d*denom d*(i+j):=by
   rw[Nat.mul_assoc,Nat.mul_comm (i+j) (denom d),←Nat.mul_assoc]
 rw[h]
theorem exponent_balance (d t:Nat)(hd:0<d):
 d*denom d*t=denom d*(d-1)*t+2*d*t+(denom d-2*d)*t:=by
 have hD:=denom_lower d hd
 have e:d=d-1+1:=by omega
 have h1:d*denom d=denom d*(d-1)+denom d:=by
   rw[Nat.mul_comm d (denom d)]
   have h:=congrArg (fun x=>denom d*x) e
   rw[Nat.mul_succ] at h
   exact h
 have h2:d*denom d=denom d*(d-1)+2*d+(denom d-2*d):=by omega
 have h3:=congrArg (fun a=>a*t) h2
 simp only[Nat.add_mul] at h3
 exact h3
theorem coarse_decay_factor (sup:SupExists (K:=K))(d i j:Nat)(hd:0<d):
 let x:=coarseScale (K:=K) d i*coarseScale d j
 x*(power (posRoot sup d x) (d-1))⁻¹*(power (posRoot sup (denom d) x) 2)⁻¹
 ≤(power (2:K)⁻¹ i*power (2:K)⁻¹ j)*(power (2:K)⁻¹ i*power (2:K)⁻¹ j):=by
 let x:=coarseScale (K:=K) d i*coarseScale d j
 let a:=power (2:K)⁻¹ (denom d*(i+j)*(d-1))
 let b:=power (2:K)⁻¹ (d*(i+j)*2)
 let c:=power (2:K)⁻¹ ((denom d-2*d)*(i+j))
 have hh:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have ha:0<a:=power_positive _ hh _
 have hb:0<b:=power_positive _ hh _
 have hc:0<c:=power_positive _ hh _
 have hane:a≠0:=by grind
 have hbne:b≠0:=by grind
 have he1:power (posRoot sup d x) (d-1)=a:=by unfold x a;rw[coarse_root_dimension sup d i j hd,power_iterate]
 have he2:power (posRoot sup (denom d) x) 2=b:=by unfold x b;rw[coarse_root_weight,power_iterate]
 have he3:x=a*b*c:=by
   unfold x a b c
   rw[coarse_product]
   have h:=exponent_balance d (i+j) hd
   have hA:denom d*(i+j)*(d-1)=denom d*(d-1)*(i+j):=by rw[Nat.mul_assoc,Nat.mul_comm (i+j) (d-1),←Nat.mul_assoc]
   have hB:d*(i+j)*2=2*d*(i+j):=by rw[Nat.mul_comm (d*(i+j)) 2,Nat.mul_assoc]
   rw[h,hA,hB,power_add,power_add]
 change x*(power (posRoot sup d x) (d-1))⁻¹*(power (posRoot sup (denom d) x) 2)⁻¹≤_
 rw[he1,he2,he3]
 have he:(a*b*c)*a⁻¹*b⁻¹=c:=by grind
 rw[he]
 have hD:=denom_lower d hd
 have hN:2≤denom d-2*d:=by omega
 have hJi:2*(i+j)≤(denom d-2*d)*(i+j):=Nat.mul_le_mul_right _ hN
 have hP:=power_index_antitone ((2:K)⁻¹) hh (by grind) (2*(i+j)) ((denom d-2*d)*(i+j)) hJi
 change c≤power (2:K)⁻¹ (2*(i+j)) at hP
 have hEq:power (2:K)⁻¹ (2*(i+j))=(power (2:K)⁻¹ i*power (2:K)⁻¹ j)*(power (2:K)⁻¹ i*power (2:K)⁻¹ j):=by
   rw[Nat.mul_comm 2 (i+j),←power_iterate,power_add]
   simp only[power];grind
 rwa[hEq] at hP
end R141PositiveRoots
#print axioms R141PositiveRoots.coarse_bin
#print axioms R141PositiveRoots.coarse_decay_factor

namespace R141PositiveRoots
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141WetUpper R141HullContinuity SmartRealCompactness SmartSupConvolution R141MarkedEmptiness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem denom_reduce (d:Nat)(hd:0<d):denom d=denom (d-1)*4:=by
 cases d with
 |zero=>omega
 |succ d=>unfold denom;simp[Nat.pow_succ]
theorem slice_weight_comparison (sup:SupExists (K:=K))(d:Nat)(hd:0<d)
 (x c z y:K)(hx:0<x)(hc:0<c)(hz:0<z)(hy:0<y)
 (h:x≤c*z⁻¹*(y*y)):
 power (posRoot sup (denom d) x) 2≤
  power (posRoot sup (denom d) c) 2*(power (posRoot sup (denom d) z) 2)⁻¹*posRoot sup (denom (d-1)) y:=by
 let q:=denom d
 have hq:0<q:=denom_pos d
 have hzi:0<z⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hz
 have hcz:0<c*z⁻¹:=OrderedRing.mul_pos hc hzi
 have hyy:0<y*y:=OrderedRing.mul_pos hy hy
 have hR:=root_mono sup q hq x _ hx h
 have h1:=root_mul sup q hq (c*z⁻¹) (y*y) hcz hyy
 have h2:=root_mul sup q hq c z⁻¹ hc hzi
 have h3:=root_mul sup q hq y y hy hy
 have h4:=root_inverse sup q hq z hz
 rw[h1,h2,h3,h4] at hR
 have hX:=root_spec sup q hq x hx
 have hC:=root_spec sup q hq c hc
 have hZ:=root_spec sup q hq z hz
 have hY:=root_spec sup q hq y hy
 have hP:=power_monotone _ _ (show 0≤posRoot sup q x by grind) hR 2
 rw[power_product,power_product,power_inverse _ (by grind)] at hP
 have hY4:power (posRoot sup q y*posRoot sup q y) 2=posRoot sup (denom (d-1)) y:=by
   have e:posRoot sup q y*posRoot sup q y=power (posRoot sup q y) 2:=by simp only[power];grind
   rw[e,power_iterate]
   change power (posRoot sup q y) 4=_
   have hh:=power_root_reduce sup (denom (d-1)) 4 (denom_pos _) (by omega) y hy
   rw[←denom_reduce d hd] at hh
   exact hh
 rw[hY4] at hP
 exact hP
theorem polar_root_load (sup:SupExists (K:=K))(d:Nat)(hd:0<d)(m A x:K)
 (_hm:0≤m)(hA:0<A)(hx:0<x)
 (h:power m d≤A*(power x (d-1))⁻¹):
 m≤posRoot sup d A*(power (posRoot sup d x) (d-1))⁻¹:=by
 have hR:=root_spec sup d hd A hA
 have hxR:=root_spec sup d hd x hx
 have hP:=power_positive _ hxR.1 (d-1)
 have hBound:0<posRoot sup d A*(power (posRoot sup d x) (d-1))⁻¹:=
   OrderedRing.mul_pos hR.1 (Field.IsOrdered.inv_pos_iff.mpr hP)
 by_cases hM:m≤posRoot sup d A*(power (posRoot sup d x) (d-1))⁻¹
 · exact hM
 · have hh:=power_strict (posRoot sup d A*(power (posRoot sup d x) (d-1))⁻¹) m hBound (by grind) d hd
   have hPne:power (posRoot sup d x) (d-1)≠0:=by grind
   rw[power_product,power_inverse _ hPne,hR.2,power_iterate,Nat.mul_comm (d-1) d,←power_iterate,hxR.2] at hh
   grind
end R141PositiveRoots
#print axioms R141PositiveRoots.slice_weight_comparison
#print axioms R141PositiveRoots.polar_root_load

