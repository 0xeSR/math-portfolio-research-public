import R141PoissonSharedTriple
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem partition_mono (sup:SupExists (K:=K))(x y:K)(hx:0≤x)(hxy:x≤y):
 SeriesValue sup x (fun _=>1)≤SeriesValue sup y (fun _=>1):=by
 have hy:0≤y:=by grind
 have hX:=series_value_conv sup x 1 hx (by grind) (fun _=>1) (fun k=>by unfold bounded;grind)
 have hY:=series_value_conv sup y 1 hy (by grind) (fun _=>1) (fun k=>by unfold bounded;grind)
 apply conv_le _ _ _ _ hX hY
 intro n
 unfold poissonPoly series
 apply R141Packing.sum_le
 intro i
 have h:=weight_monotone x y hx hxy i.val
 grind
theorem budget_mono_base (sup:SupExists (K:=K))(L y M:K)(hy:0≤y)(hyL:y≤L)(hM:0≤M):
 TaylorBudgetRange sup L y M≤TaylorBudgetRange sup L L M:=by
 have h:=partition_mono sup y L hy hyL
 unfold TaylorBudgetRange
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤2*M by grind)
 grind
noncomputable def UniformSharedBudget (sup:SupExists (K:=K))(L M:K):K:=
  (TaylorBudgetRange sup L L M+2*(2*M)+L*TaylorBudgetRange sup L L (2*M)+TaylorBudgetRange sup L L M)
    +2*(4*M)+L*TaylorBudgetRange sup L L (4*M)+TaylorBudgetRange sup L L M
theorem uniform_shared_budget_nonneg (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M):
 0≤UniformSharedBudget sup L M:=by
 have h1:=budget_range_nonneg sup L L M hL hL hM
 have h2:=budget_range_nonneg sup L L (2*M) hL hL (by grind)
 have h3:=budget_range_nonneg sup L L (4*M) hL hL (by grind)
 have h4:=OrderedRing.mul_nonneg hL h2
 have h5:=OrderedRing.mul_nonneg hL h3
 unfold UniformSharedBudget;grind
end R141PoissonAnalytic
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution SmartCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem shared_triple_taylor_uniform (sup:SupExists (K:=K))(L y M:K)(hy:0≤y)(hy1:y≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→K)(hf:∀i j k,bounded M (f i j k)):
 ∀x,0≤x→x≤L→
 Bound (UniformSharedBudget sup L M*((x-y)*(x-y)))
     (sharedTripleRange sup L x f-sharedTripleRange sup L y f-(x-y)*sharedTripleRange sup L y (sharedDiffRange f)):=by
 let b:=L-y
 have hb:0≤b:=by grind
 have hb1:b≤L:=by grind
 let C1:=TaylorBudgetRange sup L b M
 let C2:=C1+2*(2*M)+L*TaylorBudgetRange sup L b (2*M)+TaylorBudgetRange sup L b M
 let C3:=C2+2*(4*M)+L*TaylorBudgetRange sup L y (4*M)+TaylorBudgetRange sup L y M
 have hC1:0≤C1:=budget_range_nonneg sup L b M (by grind) hb hM
 have hC2:0≤C2:=by
   have h1:=budget_range_nonneg sup L b (2*M) (by grind) hb (by grind)
   have h2:=OrderedRing.mul_nonneg (show 0≤L by grind) h1
   unfold C2;grind
 have hC3:0≤C3:=by
   have h1:=budget_range_nonneg sup L y (4*M) (by grind) hy (by grind)
   have h2:=budget_range_nonneg sup L y M (by grind) hy hM
   have h3:=OrderedRing.mul_nonneg (show 0≤L by grind) h1
   unfold C3;grind
 intro x hx hx1
 let a:=L-x
 have ha:0≤a:=by grind
 have ha1:a≤L:=by grind
 let d:=x-y
 let U:=fun i j=>PoissonExpectation sup a (f i j)
 let V:=fun i j=>PoissonExpectation sup b (f i j)
 let G:=fun i j=>PoissonExpectation sup b (fun k=>f i j k-f i j (k+1))
 have hU:∀i j,bounded M (U i j):=fun i j=>poisson_expectation_bound sup a M ha hM _ (hf i j)
 have hV:∀i j,bounded M (V i j):=fun i j=>poisson_expectation_bound sup b M hb hM _ (hf i j)
 have hG:∀i j,bounded (2*M) (G i j):=fun i j=>poisson_expectation_bound sup b (2*M) hb (by grind) _ (fun k=>by
   have h:=bound_sub _ _ _ _ (hf i j k) (hf i j (k+1));unfold bounded Bound at *;grind)
 have hT1:∀i j,Bound (C1*(d*d)) (U i j-V i j-d*G i j):=by
   intro i j
   have h:=expectation_taylor_range sup L a b M ha ha1 hb hb1 hM _ (hf i j)
   have hNeg:PoissonExpectation sup b (fun k=>f i j (k+1)-f i j k)= -G i j:=by
     unfold G
     rw[poisson_expectation_sub sup b M hb hM _ _ (hf i j) (fun k=>hf i j (k+1))]
     rw[poisson_expectation_sub sup b M hb hM _ _ (fun k=>hf i j (k+1)) (hf i j)]
     grind
   rw[hNeg] at h
   have he:a-b= -d:=by unfold a b d;grind
   rw[he] at h
   unfold C1 U V Bound at *
   grind
 let P:=fun i=>PoissonExpectation sup a (U i)
 let Q:=fun i=>PoissonExpectation sup b (V i)
 let J:=fun i=>PoissonExpectation sup b (fun j=>G i j)-
           PoissonExpectation sup b (fun j=>V i (j+1)-V i j)
 have hP:∀i,bounded M (P i):=fun i=>poisson_expectation_bound sup a M ha hM _ (hU i)
 have hQ:∀i,bounded M (Q i):=fun i=>poisson_expectation_bound sup b M hb hM _ (hV i)
 have hJ:∀i,bounded (4*M) (J i):=by
   intro i
   have h1:=poisson_expectation_bound sup b (2*M) hb (by grind) _ (hG i)
   have h2:=poisson_expectation_bound sup b (2*M) hb (by grind) (fun j=>V i (j+1)-V i j) (fun j=>by
     have h:=bound_sub _ _ _ _ (hV i (j+1)) (hV i j);unfold Bound bounded at *;grind)
   have h:=bound_sub _ _ _ _ h1 h2
   unfold J Bound bounded at *;grind
 have hT2:∀i,Bound (C2*(d*d)) (P i-Q i-d*J i):=by
   intro i
   have h:=expectation_family_taylor_range sup L x y a b (-1) M (2*M) C1 hx hx1 hy hy1 ha ha1 hb hb1
      (Or.inr rfl) (by unfold a b;grind) hM (by grind) hC1 (U i) (V i) (G i) (hU i) (hV i) (hG i) (hT1 i)
   unfold P Q J C2 d Bound at *
   grind
 have hT3:=expectation_family_taylor_range sup L x y x y 1 M (4*M) C2 hx hx1 hy hy1 hx hx1 hy hy1
    (Or.inl rfl) (by grind) hM (by grind) hC2 P Q J hP hQ hJ hT2
 have hE:PoissonExpectation sup y J+PoissonExpectation sup y (fun i=>Q (i+1)-Q i)=sharedTripleRange sup L y (sharedDiffRange f):=by
   let W:=fun i j k=>sharedDiffRange f i j k
   let N:=fun i j=>PoissonExpectation sup b (W i j)
   let H:=fun i=>PoissonExpectation sup b (N i)
   have hN:∀i j,N i j=V (i+1) j-V i j-(V i (j+1)-V i j)+G i j:=by
     intro i j
     let F1:=fun k=>f (i+1) j k-f i j k
     let F2:=fun k=>f i (j+1) k-f i j k
     let F3:=fun k=>f i j k-f i j (k+1)
     have hF1:∀k,bounded (2*M) (F1 k):=fun k=>by have h:=bound_sub _ _ _ _ (hf (i+1) j k) (hf i j k);unfold F1 Bound bounded at *;grind
     have hF2:∀k,bounded (2*M) (F2 k):=fun k=>by have h:=bound_sub _ _ _ _ (hf i (j+1) k) (hf i j k);unfold F2 Bound bounded at *;grind
     have hF3:∀k,bounded (2*M) (F3 k):=fun k=>by have h:=bound_sub _ _ _ _ (hf i j k) (hf i j (k+1));unfold F3 Bound bounded at *;grind
     have hW:W i j=(fun k=>F1 k-F2 k+F3 k):=by funext k;unfold W F1 F2 F3 sharedDiffRange;grind
     have hF12:∀k,bounded (4*M) (F1 k-F2 k):=fun k=>by have h:=bound_sub _ _ _ _ (hF1 k) (hF2 k);unfold Bound bounded at *;grind
     unfold N
     rw[hW,expectation_add_any sup b (4*M) (2*M) hb (by grind) (by grind) _ _ hF12 hF3]
     rw[poisson_expectation_sub sup b (2*M) hb (by grind) F1 F2 hF1 hF2]
     unfold F1 F2 F3 V G
     rw[poisson_expectation_sub sup b M hb hM _ _ (hf (i+1) j) (hf i j),
        poisson_expectation_sub sup b M hb hM _ _ (hf i (j+1)) (hf i j)]
   have hH:∀i,H i=Q (i+1)-Q i+J i:=by
     intro i
     let F1:=fun j=>V (i+1) j-V i j
     let F2:=fun j=>V i (j+1)-V i j
     have hF1:∀j,bounded (2*M) (F1 j):=fun j=>by have h:=bound_sub _ _ _ _ (hV (i+1) j) (hV i j);unfold F1 Bound bounded at *;grind
     have hF2:∀j,bounded (2*M) (F2 j):=fun j=>by have h:=bound_sub _ _ _ _ (hV i (j+1)) (hV i j);unfold F2 Bound bounded at *;grind
     have hF12:∀j,bounded (4*M) (F1 j-F2 j):=fun j=>by have h:=bound_sub _ _ _ _ (hF1 j) (hF2 j);unfold Bound bounded at *;grind
     have he:N i=(fun j=>F1 j-F2 j+G i j):=funext (hN i)
     unfold H
     rw[he,expectation_add_any sup b (4*M) (2*M) hb (by grind) (by grind) _ _ hF12 (hG i)]
     rw[poisson_expectation_sub sup b (2*M) hb (by grind) F1 F2 hF1 hF2]
     unfold F1 Q J
     rw[poisson_expectation_sub sup b M hb hM _ _ (hV (i+1)) (hV i)]
     unfold F2;grind
   have he:H=(fun i=>(Q (i+1)-Q i)+J i):=funext hH
   have hVQ:∀i,bounded (2*M) (Q (i+1)-Q i):=fun i=>by have h:=bound_sub _ _ _ _ (hQ (i+1)) (hQ i);unfold Bound bounded at *;grind
   change _=PoissonExpectation sup y H
   rw[he,expectation_add_any sup y (2*M) (4*M) hy (by grind) (by grind) _ _ hVQ hJ]
   grind
 have ht:sharedTripleRange sup L x f=PoissonExpectation sup x P:=rfl
 have hs:sharedTripleRange sup L y f=PoissonExpectation sup y Q:=rfl
 rw[ht,hs,←hE]
 have hR:Bound (C3*((x-y)*(x-y))) (PoissonExpectation sup x P-PoissonExpectation sup y Q-(x-y)*(PoissonExpectation sup y J+PoissonExpectation sup y (fun i=>Q (i+1)-Q i))):=by
   unfold C3 Bound at *;grind
 apply bound_relax _ _ _ hR
 have hL:0≤L:=by grind
 have hBM:=budget_mono_base sup L b M hb hb1 hM
 have hBD:=budget_mono_base sup L b (2*M) hb hb1 (by grind)
 have hBY:=budget_mono_base sup L y (4*M) hy hy1 (by grind)
 have hBMY:=budget_mono_base sup L y M hy hy1 hM
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hBD hL
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hBY hL
 have hle:C3≤UniformSharedBudget sup L M:=by unfold C3 C2 C1 UniformSharedBudget;grind
 have hd:0≤(x-y)*(x-y):=by rw[←mag_sq];exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
 exact OrderedRing.mul_le_mul_of_nonneg_right hle hd
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.shared_triple_taylor_uniform
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def leftSums (D:K→K)(L:K)(n:Nat):K:=
 let h:=L/((n+1:Nat):K)
 series (fun j=>h*D ((j:K)*h)) (n+1)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_constant (a:K)(n:Nat):series (fun _=>a) n=(n:K)*a:=by
 induction n with
 |zero=>change (0:K)=(0:Nat)*a;grind
 |succ n ih=>rw[series_succ,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem series_telescope (F:Nat→K)(n:Nat):series (fun i=>F (i+1)-F i) n=F n-F 0:=by
 induction n with
 |zero=>change (0:K)=F 0-F 0;grind
 |succ n ih=>rw[series_succ,ih];grind
theorem riemann_taylor_error (F D:K→K)(L C:K)(hL:0≤L)(_hC:0≤C)
 (hT:∀x y,0≤x→x≤L→0≤y→y≤L→Bound (C*((x-y)*(x-y))) (F x-F y-(x-y)*D y))(n:Nat):
 Bound (C*(L*L)*((n+1:Nat):K)⁻¹) (F L-F 0-leftSums D L n):=by
 let N:=n+1
 let h:=L/(N:K)
 have hN:0<(N:K):=cast_succ_positive n
 have hNi:0≤(N:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hcan:(N:K)*(N:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h0:0≤h:=by
   have hh:=OrderedRing.mul_nonneg hL hNi
   unfold h;grind
 have he:(N:K)*h=L:=by unfold h;grind
 let p:=fun i:Nat=>(i:K)*h
 have hP:∀i,i≤N→0≤p i∧p i≤L:=by
   intro i hi
   have h1:=OrderedRing.mul_nonneg (nat_nonnegative (K:=K) i) h0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right (nat_le (K:=K) hi) h0
   change 0≤(i:K)*h∧(i:K)*h≤L
   rw[he] at h2
   exact ⟨h1,h2⟩
 have hdp:∀i,p (i+1)-p i=h:=by intro i;unfold p;grind
 have hR:∀i,i<N→Bound (C*(h*h)) (F (p (i+1))-F (p i)-h*D (p i)):=by
   intro i hi
   have hp:=hP i (by omega)
   have hp1:=hP (i+1) (by omega)
   have hh:=hT (p (i+1)) (p i) hp1.1 hp1.2 hp.1 hp.2
   rwa[hdp i] at hh
 have hs:=series_bound (fun i=>F (p (i+1))-F (p i)-h*D (p i)) (fun _=>C*(h*h)) N hR
 rw[series_sub,series_telescope (fun i=>F (p i)) N,series_constant] at hs
 have hpn:p N=L:=he
 have hp0:p 0=0:=by unfold p;grind
 rw[hpn,hp0] at hs
 have hSum:series (fun i=>h*D (p i)) N=leftSums D L n:=rfl
 rw[hSum] at hs
 have hE:(N:K)*(C*(h*h))=C*(L*L)*((n+1:Nat):K)⁻¹:=by
   change (N:K)*(C*(h*h))=C*(L*L)*(N:K)⁻¹
   calc
     _=C*((N:K)*h)*h:=by grind
     _=C*L*h:=by rw[he]
     _=_:=by unfold h;grind
 rwa[hE] at hs
theorem riemann_taylor_integral (sup:SupExists (K:=K))(F D:K→K)(L C:K)(hL:0≤L)(hC:0≤C)
 (hT:∀x y,0≤x→x≤L→0≤y→y≤L→Bound (C*((x-y)*(x-y))) (F x-F y-(x-y)*D y)):
 Conv (leftSums D L) (F L-F 0):=by
 let E:=fun n=>C*(L*L)*((n+1:Nat):K)⁻¹
 have h:=conv_mul (fun _=>C*(L*L)) _ _ _ (conv_const _) (reciprocal_null sup)
 have he:C*(L*L)*0=0:=by grind
 rw[he] at h
 apply conv_by_bound _ E _ h
 intro n
 have hh:=riemann_taylor_error F D L C hL hC hT n
 unfold Bound E at *
 grind
theorem shared_triple_integral (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→K)(hf:∀i j k,bounded M (f i j k)):
 Conv (leftSums (fun y=>sharedTripleRange sup L y (sharedDiffRange f)) L)
      (sharedTripleRange sup L L f-sharedTripleRange sup L 0 f):=by
 apply riemann_taylor_integral sup (fun y=>sharedTripleRange sup L y f) (fun y=>sharedTripleRange sup L y (sharedDiffRange f)) L (UniformSharedBudget sup L M) hL (uniform_shared_budget_nonneg sup L M hL hM)
 intro x y hx hxL hy hyL
 exact shared_triple_taylor_uniform sup L y M hy hyL hM f hf x hx hxL
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.riemann_taylor_integral
#print axioms R141PoissonAnalytic.shared_triple_integral
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem poisson_series_zero_weight (n:Nat):weight (0:K) (n+1)=0:=by
 simp only[weight];grind
theorem poisson_expectation_zero (sup:SupExists (K:=K))(M:K)(hM:0≤M)(φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 PoissonExpectation sup 0 φ=φ 0:=by
 have h:∀n,poissonPoly 0 φ (n+1)=φ 0:=by
   intro n;induction n with
   |zero=>unfold poissonPoly series;change (0:K)+weight 0 0*φ 0=φ 0;unfold weight;grind
   |succ n ih=>
     unfold poissonPoly at *
     rw[series_succ,ih,poisson_series_zero_weight];grind
 have h1:=series_value_conv sup 0 M (by grind) hM φ hφ
 have h2:=conv_reindex_ge _ _ h1 (fun n=>n+1) (fun n=>by omega)
 have he:(fun n=>poissonPoly 0 φ (n+1))=(fun _=>φ 0):=funext h
 rw[he] at h2
 have hX:=conv_unique _ _ _ h2 (conv_const (φ 0))
 have hOne:∀n,poissonPoly 0 (fun _=>(1:K)) (n+1)=1:=by
   intro n;induction n with
   |zero=>unfold poissonPoly series;change (0:K)+weight 0 0*1=1;unfold weight;grind
   |succ n ih=>
     unfold poissonPoly at *
     rw[series_succ,ih,poisson_series_zero_weight];grind
 have h3:=series_value_conv sup 0 1 (by grind) (by grind) (fun _=>1) (fun k=>by unfold bounded;grind)
 have h4:=conv_reindex_ge _ _ h3 (fun n=>n+1) (fun n=>by omega)
 have he2:(fun n=>poissonPoly 0 (fun _=>(1:K)) (n+1))=(fun _=>1):=funext hOne
 rw[he2] at h4
 have hD:=conv_unique _ _ _ h4 (conv_const (1:K))
 unfold PoissonExpectation
 rw[hX,hD];grind
theorem poisson_expectation_const (sup:SupExists (K:=K))(lam c:K)(hlam:0≤lam):
 PoissonExpectation sup lam (fun _=>c)=c:=by
 have h1:PoissonExpectation sup lam (fun _=>1)=1:=by
   unfold PoissonExpectation
   have hn:=partition_ge_one sup lam hlam
   grind
 have h2:=poisson_expectation_scale sup lam 1 c hlam (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
 have he:(fun _:Nat=>c*1)=(fun _=>c):=by funext i;grind
 rw[he,h1] at h2;grind
theorem shared_count_endpoints (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M)
 (G H:Nat→K)(hG:∀k,bounded M (G k))(hH:∀k,bounded M (H k)):
 sharedTripleRange sup L L (fun i j k=>H (i+j)*G (i+k))=PoissonExpectation sup L (fun i=>H i*G i)∧
 sharedTripleRange sup L 0 (fun i j k=>H (i+j)*G (i+k))=PoissonExpectation sup L H*PoissonExpectation sup L G:=by
 let f:=fun i j k=>H (i+j)*G (i+k)
 have hF:∀i j k,bounded (M*M) (f i j k):=fun i j k=>bound_product _ _ _ _ hM hM (hH (i+j)) (hG (i+k))
 have hMM:=OrderedRing.mul_nonneg hM hM
 constructor
 · unfold sharedTripleRange
   have h0:L-L=0:=by grind
   rw[h0]
   have hA:(fun i j=>PoissonExpectation sup 0 (fun k=>H (i+j)*G (i+k)))=
        (fun i j=>H (i+j)*G i):=by
     funext i j
     rw[poisson_expectation_zero sup (M*M) hMM _ (hF i j)]
     rfl
   have hB:(fun i=>PoissonExpectation sup 0 (fun j=>H (i+j)*G i))=(fun i=>H i*G i):=by
     funext i
     rw[poisson_expectation_zero sup (M*M) hMM _ (fun j=>bound_product _ _ _ _ hM hM (hH (i+j)) (hG i))]
     rfl
   congr 1
   funext i
   have he:(fun j=>PoissonExpectation sup 0 (fun k=>H (i+j)*G (i+k)))=(fun j=>H (i+j)*G i):=by funext j;exact congrFun (congrFun hA i) j
   change PoissonExpectation sup 0 (fun j=>PoissonExpectation sup 0 (fun k=>H (i+j)*G (i+k)))=H i*G i
   rw[he]
   exact congrFun hB i
 · unfold sharedTripleRange
   have h0:L-0=L:=by grind
   rw[h0]
   rw[poisson_expectation_zero sup (M*M) hMM _ (fun i=>poisson_expectation_bound sup L (M*M) hL hMM _ (fun j=>
      poisson_expectation_bound sup L (M*M) hL hMM _ (hF i j)))]
   have he:(fun j=>PoissonExpectation sup L (fun k=>H (0+j)*G (0+k)))=(fun j=>H j*PoissonExpectation sup L G):=by
     funext j
     simp only[Nat.zero_add]
     exact poisson_expectation_scale sup L M (H j) hL hM G hG
   rw[he]
   have hh:(fun j=>H j*PoissonExpectation sup L G)=(fun j=>PoissonExpectation sup L G*H j):=by funext j;grind
   rw[hh,poisson_expectation_scale sup L M _ hL hM H hH]
   grind
theorem count_poisson_covariance_integral (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M)
 (G H:Nat→K)(hG:∀k,bounded M (G k))(hH:∀k,bounded M (H k)):
 Conv (leftSums (fun y=>sharedTripleRange sup L y (fun i j k=>(H (i+j+1)-H (i+j))*(G (i+k+1)-G (i+k)))) L)
   (PoissonExpectation sup L (fun i=>H i*G i)-PoissonExpectation sup L H*PoissonExpectation sup L G):=by
 have h:=shared_triple_integral sup L (M*M) hL (OrderedRing.mul_nonneg hM hM) (fun i j k=>H (i+j)*G (i+k))
   (fun i j k=>bound_product _ _ _ _ hM hM (hH (i+j)) (hG (i+k)))
 have hE:=shared_count_endpoints sup L M hL hM G H hG hH
 rw[hE.1,hE.2] at h
 have he:=funext (fun i=>funext (fun j=>funext (fun k=>count_poisson_common_cancellation G H i j k)))
 rwa[he] at h
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.count_poisson_covariance_integral
