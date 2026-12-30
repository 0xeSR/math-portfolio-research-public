
import R141PoissonCountMomentsTail
import R141ScalarStein
namespace R141RealExponential
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141PoissonSeries R141Determinant R141ScalarStein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def expReal (sup:SupExists (K:=K))(x:K):K:=open Classical in
 if 0≤x then SeriesValue sup x (fun _=>1) else (SeriesValue sup (-x) (fun _=>1))⁻¹
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem exp_nonneg_argument (sup:SupExists (K:=K))(x:K)(hx:0≤x):
 expReal sup x=SeriesValue sup x (fun _=>1):=by unfold expReal;rw[if_pos hx]
theorem exp_positive (sup:SupExists (K:=K))(x:K):0<expReal sup x:=by
 unfold expReal
 split
 · have h:=partition_ge_one sup x ‹0≤x›;grind
 · have hp:=partition_ge_one sup (-x) (by grind)
   exact Field.IsOrdered.inv_pos_iff.mpr (by grind)
theorem exp_zero (sup:SupExists (K:=K)):expReal sup 0=1:=by
 rw[exp_nonneg_argument sup 0 (by grind)]
 have h:=partition_nat_power sup 0
 have e:((0:Nat):K)=0:=by grind
 rw[e] at h
 exact h
theorem exp_neg (sup:SupExists (K:=K))(x:K):expReal sup (-x)=(expReal sup x)⁻¹:=by
 by_cases hx:0≤x
 · by_cases hx':0≤-x
   · have e:x=0:=by grind
     rw[e,show -(0:K)=0 by grind,exp_zero];grind
   · unfold expReal
     rw[if_neg hx',if_pos hx]
     have e:- -x=x:=by grind
     rw[e]
 · unfold expReal
   rw[if_pos (show 0≤-x by grind),if_neg hx]
   grind
theorem exp_add_nonnegative (sup:SupExists (K:=K))(x y:K)(hx:0≤x)(hy:0≤y):
 expReal sup (x+y)=expReal sup x*expReal sup y:=by
 rw[exp_nonneg_argument sup (x+y) (by grind),exp_nonneg_argument sup x hx,exp_nonneg_argument sup y hy]
 exact poisson_partition_add sup x y hx hy
theorem exp_add_mixed (sup:SupExists (K:=K))(x y:K)(hx:0≤x)(hy:y≤0):
 expReal sup (x+y)=expReal sup x*expReal sup y:=by
 have h:=exp_neg sup y
 have hyne:expReal sup y≠0:=by have h:=exp_positive sup y;grind
 have hxne:expReal sup x≠0:=by have h:=exp_positive sup x;grind
 by_cases hxy:0≤x+y
 · have hh:=exp_add_nonnegative sup (x+y) (-y) hxy (by grind)
   have e:x+y+ -y=x:=by grind
   rw[e,h] at hh
   grind
 · have hh:=exp_add_nonnegative sup x (-(x+y)) hx (by grind)
   have e:x+ -(x+y)= -y:=by grind
   rw[e,h,exp_neg sup (x+y)] at hh
   have hne:expReal sup (x+y)≠0:=by have h:=exp_positive sup (x+y);grind
   grind
theorem exp_add (sup:SupExists (K:=K))(x y:K):
 expReal sup (x+y)=expReal sup x*expReal sup y:=by
 by_cases hx:0≤x <;> by_cases hy:0≤y
 · exact exp_add_nonnegative sup x y hx hy
 · exact exp_add_mixed sup x y hx (by grind)
 · have h:=exp_add_mixed sup y x hy (by grind)
   have e:y+x=x+y:=by grind
   rw[e] at h;grind
 · have h:=exp_add_nonnegative sup (-x) (-y) (by grind) (by grind)
   have e:-x+ -y= -(x+y):=by grind
   rw[e,exp_neg sup (x+y),exp_neg sup x,exp_neg sup y] at h
   have h1:expReal sup x≠0:=by have hh:=exp_positive sup x;grind
   have h2:expReal sup y≠0:=by have hh:=exp_positive sup y;grind
   have h3:expReal sup (x+y)≠0:=by have hh:=exp_positive sup (x+y);grind
   grind
end R141RealExponential
#print axioms R141RealExponential.exp_add

namespace R141RealExponential
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonAnalytic R141PoissonSeries R141Determinant R141ScalarStein
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem exp_ge_one (sup:SupExists (K:=K))(x:K)(hx:0≤x):1≤expReal sup x:=by
 rw[exp_nonneg_argument sup x hx];exact partition_ge_one sup x hx
theorem exp_monotone (sup:SupExists (K:=K))(x y:K)(hxy:x≤y):expReal sup x≤expReal sup y:=by
 have h1:=exp_ge_one sup (y-x) (by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0≤expReal sup x by have h:=exp_positive sup x;grind)
 have h3:=exp_add sup x (y-x)
 have e:x+(y-x)=y:=by grind
 rw[e] at h3
 grind
theorem exp_taylor_small_positive (sup:SupExists (K:=K))(t:K)(ht:0≤t)(ht1:t≤1):
 Bound ((expReal sup 1/2)*(t*t)) (expReal sup t-1-t):=by
 have h:=series_value_taylor sup t 0 1 1 ht (by grind) ht1 (by grind) (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
 have h0:SeriesValue sup (0:K) (fun _=>1)=1:=by
   have hh:=exp_zero sup
   rw[exp_nonneg_argument sup 0 (by grind)] at hh
   exact hh
 rw[h0,←exp_nonneg_argument sup t ht,←exp_nonneg_argument sup 1 (by grind)] at h
 unfold Bound at *
 grind
theorem exp_taylor_small_negative (sup:SupExists (K:=K))(t:K)(ht:0≤t)(ht1:t≤1):
 Bound ((1+expReal sup 1/2)*(t*t)) (expReal sup (-t)-1+t):=by
 let E:=expReal sup t
 let R:=E-1-t
 let C:=expReal sup 1/2
 have hE:1≤E:=exp_ge_one sup t ht
 have hEp:0<E:=by grind
 have hEi:0<E⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hEp
 have hEe:E≠0:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hE (show 0≤E⁻¹ by grind)
 have hEi1:E⁻¹≤1:=by grind
 have hR:Bound (C*(t*t)) R:=exp_taylor_small_positive sup t ht ht1
 have hT:Bound 1 (t-1):=by unfold Bound;grind
 have hTR:Bound (1*(C*(t*t))) ((t-1)*R):=bounded_mul _ _ _ _ hT hR
 have hD:0≤t*t:=OrderedRing.mul_nonneg ht ht
 have hd:Bound (t*t) (t*t):=by unfold Bound;grind
 have hA:=bound_add _ _ _ _ hd hTR
 have hI:Bound 1 E⁻¹:=by unfold Bound;grind
 have hB:Bound (1*(t*t+1*(C*(t*t)))) (E⁻¹*(t*t+(t-1)*R)):=bounded_mul _ _ _ _ hI hA
 rw[exp_neg]
 change Bound ((1+C)*(t*t)) (E⁻¹-1+t)
 have hEq:E⁻¹*(t*t+(t-1)*R)=E⁻¹-1+t:=by unfold R;grind
 rw[hEq] at hB
 exact bound_relax _ _ _ hB (by grind)
theorem exp_local_slope (sup:SupExists (K:=K)):
 LocalSlope (expReal sup) (expReal sup):=by
 classical
 intro x eps he
 let E:=expReal sup x
 let C:=1+expReal sup 1/2
 have hE:0<E:=exp_positive sup x
 have hC:0<C:=by have h:=exp_positive sup (1:K);unfold C;grind
 have hEC:0<E*C:=OrderedRing.mul_pos hE hC
 let d:=eps*(E*C)⁻¹
 have hd:0<d:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hEC)
 let delta:=if d≤1 then d else 1
 have hdelta:0<delta∧delta≤d∧delta≤1:=by unfold delta;split<;>grind
 have hne:E*C≠0:=by grind
 have hEd:E*C*d=eps:=by unfold d;grind
 have hEB:Bound E E:=by unfold Bound;grind
 refine ⟨delta,hdelta.1,?_,?_⟩
 · intro y hxy hy
   let t:=y-x
   have ht:0≤t:=by unfold t;grind
   have ht1:t≤1:=by unfold t;grind
   have htd:t≤d:=by unfold t;grind
   have hEq:x+t=y:=by unfold t;grind
   have h:=exp_add sup x t
   rw[hEq] at h
   have hR:=exp_taylor_small_positive sup t ht ht1
   have hT:0≤t*t:=OrderedRing.mul_nonneg ht ht
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right (show expReal sup 1/2≤C by unfold C;grind) hT
   have hR':Bound (C*(t*t)) (expReal sup t-1-t):=bound_relax _ _ _ hR hM
   have hR2:Bound (E*(C*(t*t))) (E*(expReal sup t-1-t)):=bounded_mul _ _ _ _ hEB hR'
   have hEq':E*(expReal sup t-1-t)=expReal sup y-expReal sup x-expReal sup x*(y-x):=by unfold E t at *;grind
   rw[hEq'] at hR2
   have hM1:=OrderedRing.mul_le_mul_of_nonneg_left htd (show 0≤E*C by grind)
   have hM2:=OrderedRing.mul_le_mul_of_nonneg_right hM1 ht
   have hAssoc:E*(C*(t*t))=(E*C*t)*t:=by grind
   have hR3:E*(C*(t*t))≤eps*t:=by rw[hAssoc];rw[hEd] at hM2;exact hM2
   exact bound_relax _ _ _ hR2 hR3
 · intro y hyx hy
   let t:=x-y
   have ht:0≤t:=by unfold t;grind
   have ht1:t≤1:=by unfold t;grind
   have htd:t≤d:=by unfold t;grind
   have hEq:x+ -t=y:=by unfold t;grind
   have h:=exp_add sup x (-t)
   rw[hEq] at h
   have hR:=exp_taylor_small_negative sup t ht ht1
   have hR2:Bound (E*(C*(t*t))) (E*(expReal sup (-t)-1+t)):=bounded_mul _ _ _ _ hEB hR
   have hEq':E*(expReal sup (-t)-1+t)= -(expReal sup x-expReal sup y-expReal sup x*(x-y)):=by unfold E t at *;grind
   rw[hEq'] at hR2
   have hM1:=OrderedRing.mul_le_mul_of_nonneg_left htd (show 0≤E*C by grind)
   have hM2:=OrderedRing.mul_le_mul_of_nonneg_right hM1 ht
   have hAssoc:E*(C*(t*t))=(E*C*t)*t:=by grind
   have hR3:E*(C*(t*t))≤eps*t:=by rw[hAssoc];rw[hEd] at hM2;exact hM2
   have hR4:=bound_relax _ _ _ hR2 hR3
   unfold Bound t at *;grind
end R141RealExponential
#print axioms R141RealExponential.exp_monotone
#print axioms R141RealExponential.exp_local_slope

