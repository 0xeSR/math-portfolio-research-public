import R141PoissonAnalytic
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem poisson_poly_bound (lam M:K)(hlam:0≤lam)(_hM:0≤M)(φ:Nat→K)(hφ:∀k,bounded M (φ k))(n:Nat):
 Bound (M*poissonPoly lam (fun _=>1) n) (poissonPoly lam φ n):=by
 have h:=series_bound (fun k=>weight lam k*φ k) (fun k=>M*weight lam k) n (by
   intro k hk
   have hp:=weight_nonneg lam hlam k
   have hlo:=OrderedRing.mul_le_mul_of_nonneg_left (hφ k).1 hp
   have hhi:=OrderedRing.mul_le_mul_of_nonneg_left (hφ k).2 hp
   unfold Bound;grind)
 rw[series_scale] at h
 unfold poissonPoly
 have he:(fun k=>weight lam k*1)=weight lam:=by funext k;grind
 rwa[he]
theorem series_value_bound (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)(φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 Bound (M*SeriesValue sup lam (fun _=>1)) (SeriesValue sup lam φ):=by
 let a:=poissonPoly lam φ
 let b:=fun n=>M*poissonPoly lam (fun _=>1) n
 have ha:=series_value_conv sup lam M hlam hM φ hφ
 have hb:Conv b (M*SeriesValue sup lam (fun _=>1)):=conv_mul _ _ _ _ (conv_const M) (series_value_conv sup lam 1 hlam (by grind) _ (fun _=>by unfold bounded;grind))
 have hh:∀n,Bound (b n) (a n):=fun n=>poisson_poly_bound lam M hlam hM φ hφ n
 exact ⟨conv_le (fun n=> -b n) a _ _ (conv_neg _ _ hb) ha (fun n=>(hh n).1),
   conv_le a b _ _ ha hb (fun n=>(hh n).2)⟩
theorem poisson_expectation_bound (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)(φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 bounded M (PoissonExpectation sup lam φ):=by
 let E:=SeriesValue sup lam (fun _=>1)
 have hE:1≤E:=partition_ge_one sup lam hlam
 have hi:0≤E⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hc:=Field.mul_inv_cancel (show E≠0 by grind)
 have hh:Bound (M*E) (SeriesValue sup lam φ):=series_value_bound sup lam M hlam hM φ hφ
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hh.1 hi
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hh.2 hi
 have hEq1: -(M*E)*E⁻¹= -M:=by calc
   _= -M*(E*E⁻¹):=by grind
   _=_:=by rw[hc];grind
 have hEq2:(M*E)*E⁻¹=M:=by calc
   _=M*(E*E⁻¹):=by grind
   _=_:=by rw[hc];grind
 rw[hEq1] at h1;rw[hEq2] at h2
 unfold PoissonExpectation bounded
 constructor <;> grind
theorem poisson_expectation_sub (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)(φ ψ:Nat→K)
 (hφ:∀k,bounded M (φ k))(hψ:∀k,bounded M (ψ k)):
 PoissonExpectation sup lam (fun k=>φ k-ψ k)=PoissonExpectation sup lam φ-PoissonExpectation sup lam ψ:=by
 unfold PoissonExpectation
 rw[series_value_sub sup lam M hlam hM φ ψ hφ hψ]
 grind
theorem poisson_expectation_scale (sup:SupExists (K:=K))(lam M c:K)(hlam:0≤lam)(hM:0≤M)(φ:Nat→K)
 (hφ:∀k,bounded M (φ k)):
 PoissonExpectation sup lam (fun k=>c*φ k)=c*PoissonExpectation sup lam φ:=by
 classical
 let C:=if 0≤c then c else -c
 have hC:0≤C:=by unfold C;split <;> grind
 have hc:Bound C c:=by unfold C Bound;split <;> grind
 have hB:∀k,bounded (C*M) (c*φ k):=fun k=>bound_product _ _ _ _ hC hM hc (hφ k)
 have h1:=series_value_conv sup lam (C*M) hlam (OrderedRing.mul_nonneg hC hM) _ hB
 have h2:=conv_mul (fun _=>c) _ _ _ (conv_const _) (series_value_conv sup lam M hlam hM φ hφ)
 have he:(fun n=>c*poissonPoly lam φ n)=poissonPoly lam (fun k=>c*φ k):=by
   funext n;unfold poissonPoly
   rw[←series_scale]
   congr 1;funext k;grind
 rw[he] at h2
 have hEq:=conv_unique _ _ _ h1 h2
 unfold PoissonExpectation
 rw[hEq];grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.poisson_expectation_bound
#print axioms R141PoissonAnalytic.poisson_expectation_scale
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution SmartCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def mag (a:K):K:=open Classical in if 0≤a then a else -a
theorem mag_nonneg (a:K):0≤mag a:=by unfold mag;split <;> grind
theorem mag_bound (a:K):Bound (mag a) a:=by unfold mag Bound;split <;> grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mag_sq (a:K):mag a*mag a=a*a:=by unfold mag;split <;> grind
theorem mag_le (a A:K)(h:Bound A a):mag a≤A:=by unfold mag;unfold Bound at h;split <;> grind
theorem mag_eq (a:K):mag a=posPart a+posPart (-a):=by
 unfold mag posPart
 by_cases h:0≤a
 · rw[if_pos h,if_pos h]
   by_cases h':0≤-a
   · rw[if_pos h'];grind
   · rw[if_neg h'];grind
 · rw[if_neg h,if_neg h,if_pos (by grind)];grind
theorem bound_add (a b A B:K)(ha:Bound A a)(hb:Bound B b):Bound (A+B) (a+b):=by unfold Bound at *;grind
theorem bound_sub (a b A B:K)(ha:Bound A a)(hb:Bound B b):Bound (A+B) (a-b):=by unfold Bound at *;grind
theorem bound_relax (a A B:K)(h:Bound A a)(hAB:A≤B):Bound B a:=by unfold Bound at *;grind
theorem normalized_taylor_uniform (sup:SupExists (K:=K))(x y L M:K)(hx:0≤x)(hy:0≤y)(hxL:x≤L)(hyL:y≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 Bound ((M*SeriesValue sup L (fun _=>1)+2*M*(SeriesValue sup y (fun _=>1)+(2:K)⁻¹*SeriesValue sup L (fun _=>1)*L))*((x-y)*(x-y)))
   (PoissonExpectation sup x φ-PoissonExpectation sup y φ-(x-y)*PoissonExpectation sup y (fun k=>φ (k+1)-φ k)):=by
 let d:=x-y
 let A:=SeriesValue sup x (fun _=>1)
 let B:=SeriesValue sup y (fun _=>1)
 let C:K:=(2:K)⁻¹*SeriesValue sup L (fun _=>1)
 let X:=SeriesValue sup x φ
 let Y:=SeriesValue sup y φ
 let D:=SeriesValue sup y (fun k=>φ (k+1))
 let P:=PoissonExpectation sup y φ
 let Q:=PoissonExpectation sup y (fun k=>φ (k+1)-φ k)
 have hL:0≤L:=by grind
 have hA:1≤A:=partition_ge_one sup x hx
 have hB:1≤B:=partition_ge_one sup y hy
 have hC:0≤C:=OrderedRing.mul_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by have h:=partition_ge_one sup L hL;grind)
 have hPA:Bound M P:=poisson_expectation_bound sup y M hy hM φ hφ
 have hQA:Bound (2*M) Q:=poisson_expectation_bound sup y (2*M) hy (by grind) _ (fun k=>by
   have h1:=hφ (k+1);have h2:=hφ k;unfold bounded at *;grind)
 have hd:0≤d*d:=by rw[←mag_sq];exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
 have hRx:Bound (M*C*(d*d)) (X-Y-d*D):=by
   have h:=series_value_taylor sup x y L M hx hy hxL hyL hM φ hφ
   unfold C d X Y D Bound at *;grind
 have hRa:Bound (C*(d*d)) (A-B-d*B):=by
   have h:=series_value_taylor sup x y L 1 hx hy hxL hyL (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
   unfold C d A B Bound at *;grind
 have hdb:Bound L d:=by unfold Bound d;grind
 have hmd:mag d≤L:=mag_le _ _ hdb
 have hD:Bound (mag d*B) (d*B):=bound_product _ _ _ _ (mag_nonneg _) (by grind) (mag_bound d) (by unfold Bound;grind)
 have hDa:Bound (mag d*B+C*(d*d)) (A-B):=by
   have h:=bound_add _ _ _ _ hD hRa
   unfold Bound at *;grind
 have hDa':Bound ((B+C*L)*mag d) (A-B):=by
   apply bound_relax _ _ _ hDa
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hmd (mag_nonneg d)
   rw[mag_sq] at h1
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 hC
   grind
 have hPB:Bound (M*(C*(d*d))) (P*(A-B-d*B)):=
   bound_product _ _ _ _ hM (OrderedRing.mul_nonneg hC hd) hPA hRa
 have hQD:Bound ((2*M)*mag d) (d*Q):=by
   have h:=bound_product _ _ _ _ (mag_nonneg d) (show 0≤2*M by grind) (mag_bound d) hQA
   unfold Bound at *;grind
 have hC2:0≤B+C*L:=by have h:=OrderedRing.mul_nonneg hC hL;grind
 have hQD':Bound (((2*M)*mag d)*((B+C*L)*mag d)) (d*Q*(A-B)):=
   bound_product _ _ _ _ (OrderedRing.mul_nonneg (by grind) (mag_nonneg d)) (OrderedRing.mul_nonneg hC2 (mag_nonneg d)) hQD hDa'
 let R:=X-Y-d*D-P*(A-B-d*B)-d*Q*(A-B)
 have hR0:=bound_sub _ _ _ _ (bound_sub _ _ _ _ hRx hPB) hQD'
 have hR:Bound ((2*M*C+2*M*(B+C*L))*(d*d)) R:=by
   have hh:=mag_sq d
   have hEq: M*C*(d*d)+M*(C*(d*d))+2*M*mag d*((B+C*L)*mag d)=(2*M*C+2*M*(B+C*L))*(d*d):=by
     calc
       _=2*M*C*(d*d)+2*M*(B+C*L)*(mag d*mag d):=by grind
       _=_:=by rw[hh];grind
   rw[hEq] at hR0
   exact hR0
 have hE:PoissonExpectation sup x φ-P-d*Q=R/A:=by
   have hP:P=Y/B:=rfl
   have hQ:Q=(D-Y)/B:=by
     unfold Q PoissonExpectation
     rw[series_value_sub sup y M hy hM _ _ (fun k=>hφ (k+1)) hφ]
   have ha:=Field.mul_inv_cancel (show A≠0 by grind)
   have hb:=Field.mul_inv_cancel (show B≠0 by grind)
   change X/A-P-d*Q=R/A
   unfold R
   rw[hP,hQ];grind
 rw[←show P=PoissonExpectation sup y φ from rfl,←show Q=PoissonExpectation sup y (fun k=>φ (k+1)-φ k) from rfl,hE]
 have hi:0≤A⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hc:=Field.mul_inv_cancel (show A≠0 by grind)
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right hA hi
 have hi1:A⁻¹≤1:=by grind
 have hInv:Bound 1 A⁻¹:=by unfold Bound;grind
 let E:K:=(2*M*C+2*M*(B+C*L))*(d*d)
 have hEp:0≤E:=by
   have h1:=OrderedRing.mul_nonneg (show 0≤2*M by grind) hC
   have h2:=OrderedRing.mul_nonneg (show 0≤2*M by grind) hC2
   exact OrderedRing.mul_nonneg (by grind) hd
 have hr:=bound_product R A⁻¹ E 1 hEp (by grind) hR hInv
 unfold Bound at *
 have h2c:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 unfold E C B d at *
 grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.normalized_taylor_uniform
