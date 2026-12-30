import R141PoissonUniformTaylor
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem expectation_add_common (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)(φ ψ:Nat→K)
 (hφ:∀k,bounded M (φ k))(hψ:∀k,bounded M (ψ k)):
 PoissonExpectation sup lam (fun k=>φ k+ψ k)=PoissonExpectation sup lam φ+PoissonExpectation sup lam ψ:=by
 have hneg:∀k,bounded M (-ψ k):=by intro k;have h:=hψ k;unfold bounded at *;grind
 have hs:=poisson_expectation_sub sup lam M hlam hM φ (fun k=> -ψ k) hφ hneg
 have h1:=poisson_expectation_scale sup lam M (-1) hlam hM ψ hψ
 have he:(fun k=> -ψ k)=(fun k=>(-1)*ψ k):=by funext k;grind
 rw[←he] at h1
 have hh:(fun k=>φ k-(-ψ k))=(fun k=>φ k+ψ k):=by funext k;grind
 rw[hh,h1] at hs
 grind
theorem expectation_sub_any (sup:SupExists (K:=K))(lam M N:K)(hlam:0≤lam)(hM:0≤M)(hN:0≤N)(φ ψ:Nat→K)
 (hφ:∀k,bounded M (φ k))(hψ:∀k,bounded N (ψ k)):
 PoissonExpectation sup lam (fun k=>φ k-ψ k)=PoissonExpectation sup lam φ-PoissonExpectation sup lam ψ:=by
 apply poisson_expectation_sub sup lam (M+N) hlam (by grind)
 · exact fun k=>bound_relax _ _ _ (hφ k) (by grind)
 · exact fun k=>bound_relax _ _ _ (hψ k) (by grind)
theorem expectation_add_any (sup:SupExists (K:=K))(lam M N:K)(hlam:0≤lam)(hM:0≤M)(hN:0≤N)(φ ψ:Nat→K)
 (hφ:∀k,bounded M (φ k))(hψ:∀k,bounded N (ψ k)):
 PoissonExpectation sup lam (fun k=>φ k+ψ k)=PoissonExpectation sup lam φ+PoissonExpectation sup lam ψ:=by
 apply expectation_add_common sup lam (M+N) hlam (by grind)
 · exact fun k=>bound_relax _ _ _ (hφ k) (by grind)
 · exact fun k=>bound_relax _ _ _ (hψ k) (by grind)
end R141PoissonAnalytic
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def TaylorBudgetRange (sup:SupExists (K:=K))(L y M:K):K:=
 M*SeriesValue sup L (fun _=>1)+2*M*(SeriesValue sup y (fun _=>1)+(2:K)⁻¹*SeriesValue sup L (fun _=>1)*L)
theorem budget_range_nonneg (sup:SupExists (K:=K))(L y M:K)(hL:0≤L)(hy:0≤y)(hM:0≤M):0≤TaylorBudgetRange sup L y M:=by
 have h1:=partition_ge_one sup L hL
 have h2:=partition_ge_one sup y hy
 have h3:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have h4:=OrderedRing.mul_nonneg h3 (show 0≤SeriesValue sup L (fun _=>1) by grind)
 have h5:=OrderedRing.mul_nonneg h4 hL
 have ha:=OrderedRing.mul_nonneg hM (show 0≤SeriesValue sup L (fun _=>1) by grind)
 have hb:=OrderedRing.mul_nonneg (show 0≤2*M by grind) (show 0≤SeriesValue sup y (fun _=>1)+(2:K)⁻¹*SeriesValue sup L (fun _=>1)*L by grind)
 unfold TaylorBudgetRange;grind
theorem expectation_taylor_range (sup:SupExists (K:=K))(L a b M:K)(ha:0≤a)(ha1:a≤L)(hb:0≤b)(hb1:b≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 Bound (TaylorBudgetRange sup L b M*((a-b)*(a-b)))
  (PoissonExpectation sup a φ-PoissonExpectation sup b φ-(a-b)*PoissonExpectation sup b (fun k=>φ (k+1)-φ k)):=by
 have h:=normalized_taylor_uniform sup a b L M ha hb ha1 hb1 hM φ hφ
 unfold TaylorBudgetRange Bound at *;grind
theorem expectation_diff_bound_range (sup:SupExists (K:=K))(L a b M:K)(ha:0≤a)(ha1:a≤L)(hb:0≤b)(hb1:b≤L)(hM:0≤M)
 (φ:Nat→K)(hφ:∀k,bounded M (φ k)):
 Bound ((2*M+L*TaylorBudgetRange sup L b M)*mag (a-b)) (PoissonExpectation sup a φ-PoissonExpectation sup b φ):=by
 let d:=a-b
 let D:=PoissonExpectation sup b (fun k=>φ (k+1)-φ k)
 let C:=TaylorBudgetRange sup L b M
 have hC:0≤C:=budget_range_nonneg sup L b M (by grind) hb hM
 have hd:Bound L d:=by unfold Bound d;grind
 have hmg:=mag_le d L hd
 have hQ:Bound (2*M) D:=poisson_expectation_bound sup b (2*M) hb (by grind) _ (fun k=>by
    have h1:=hφ (k+1);have h2:=hφ k;unfold bounded at *;grind)
 have hmul:=bound_product d D (mag d) (2*M) (mag_nonneg _) (by grind) (mag_bound _) hQ
 have hR:=expectation_taylor_range sup L a b M ha ha1 hb hb1 hM φ hφ
 have hsum:=bound_add _ _ _ _ hmul hR
 have hle:mag d*(2*M)+C*(d*d)≤(2*M+L*C)*mag d:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right hmg (mag_nonneg d)
   rw[mag_sq] at h
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h hC
   grind
 have h:=bound_relax _ _ _ hsum hle
 unfold Bound d D C at *;grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.expectation_diff_bound_range
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem expectation_family_taylor_range (sup:SupExists (K:=K))(L x y a b σ M D C:K)
 (hx:0≤x)(hx1:x≤L)(hy:0≤y)(hy1:y≤L)(ha:0≤a)(ha1:a≤L)(hb:0≤b)(hb1:b≤L)
 (hs:σ=1∨σ= -1)(hRate:a-b=σ*(x-y))(hM:0≤M)(hD:0≤D)(hC:0≤C)
 (f g h:Nat→K)(hf:∀k,bounded M (f k))(hg:∀k,bounded M (g k))(hh:∀k,bounded D (h k))
 (hTaylor:∀k,Bound (C*((x-y)*(x-y))) (f k-g k-(x-y)*h k)):
 Bound ((C+2*D+L*TaylorBudgetRange sup L b D+TaylorBudgetRange sup L b M)*((x-y)*(x-y)))
  (PoissonExpectation sup a f-PoissonExpectation sup b g-(x-y)*(PoissonExpectation sup b h+
     σ*PoissonExpectation sup b (fun k=>g (k+1)-g k))):=by
 let d:=x-y
 have hd:0≤d*d:=by rw[←mag_sq];exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
 have hdB:Bound L d:=by unfold Bound d;grind
 let c:=mag d
 have hc:0≤c:=mag_nonneg _
 have hcs:c*c=d*d:=mag_sq _
 have hRateSq:(a-b)*(a-b)=d*d:=by rcases hs with hs|hs <;> rw[hRate,hs] <;> grind
 have hRateMag:mag (a-b)=c:=by
   change mag (a-b)=mag d
   rcases hs with hs|hs
   · have he:a-b=d:=by rw[hRate,hs];grind
     rw[he]
   · have he:a-b= -d:=by rw[hRate,hs];grind
     rw[he]
     unfold mag
     by_cases h:0≤d
     · rw[if_pos h]
       by_cases h':0≤-d
       · rw[if_pos h'];grind
       · rw[if_neg h'];grind
     · rw[if_neg h,if_pos (by grind)]
 let R:=fun k=>f k-g k-d*h k
 have hR:=poisson_expectation_bound sup a (C*(d*d)) ha (OrderedRing.mul_nonneg hC hd) R hTaylor
 have hF:∀k,bounded (2*M) (f k-g k):=fun k=>by
    have he:=bound_sub _ _ _ _ (hf k) (hg k)
    unfold bounded Bound at *;grind
 have hDh:∀k,bounded (c*D) (d*h k):=fun k=>bound_product _ _ _ _ hc hD (mag_bound _) (hh k)
 have hE:PoissonExpectation sup a R=
      PoissonExpectation sup a f-PoissonExpectation sup a g-d*PoissonExpectation sup a h:=by
   unfold R
   rw[expectation_sub_any sup a (2*M) (c*D) ha (by grind) (OrderedRing.mul_nonneg hc hD) _ _ hF hDh]
   rw[poisson_expectation_sub sup a M ha hM f g hf hg,poisson_expectation_scale sup a D d ha hD h hh]
 rw[hE] at hR
 have hDiff:=expectation_diff_bound_range sup L a b D ha ha1 hb hb1 hD h hh
 rw[hRateMag] at hDiff
 have hBD:=budget_range_nonneg sup L b D (by grind) hb hD
 have hBD':0≤2*D+L*TaylorBudgetRange sup L b D:=by
   have hh:=OrderedRing.mul_nonneg (show 0≤L by grind) hBD
   grind
 have hCross:=bound_product d (PoissonExpectation sup a h-PoissonExpectation sup b h)
    c ((2*D+L*TaylorBudgetRange sup L b D)*c) hc (OrderedRing.mul_nonneg hBD' hc) (mag_bound d) hDiff
 have hCross':Bound ((2*D+L*TaylorBudgetRange sup L b D)*(d*d)) (d*(PoissonExpectation sup a h-PoissonExpectation sup b h)):=by
   have he:c*((2*D+L*TaylorBudgetRange sup L b D)*c)=(2*D+L*TaylorBudgetRange sup L b D)*(d*d):=by
      calc
       _=(2*D+L*TaylorBudgetRange sup L b D)*(c*c):=by grind
       _=_:=by rw[hcs]
   rwa[he] at hCross
 have hT:=expectation_taylor_range sup L a b M ha ha1 hb hb1 hM g hg
 rw[hRateSq,hRate] at hT
 have hSum:=bound_add _ _ _ _ (bound_add _ _ _ _ hR hCross') hT
 unfold Bound bounded at *
 grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.expectation_family_taylor_range
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution SmartCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def sharedTripleRange (sup:SupExists (K:=K))(L u:K)(f:Nat→Nat→Nat→K):K:=
 PoissonExpectation sup u (fun i=>PoissonExpectation sup (L-u) (fun j=>PoissonExpectation sup (L-u) (f i j)))
def sharedDiffRange (f:Nat→Nat→Nat→K)(i j k:Nat):K:=
 (f (i+1) j k-f i j k)-(f i (j+1) k-f i j k)-(f i j (k+1)-f i j k)
theorem shared_triple_taylor_range (sup:SupExists (K:=K))(L y M:K)(hy:0≤y)(hy1:y≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→K)(hf:∀i j k,bounded M (f i j k)):
 ∃C:K,0≤C∧∀x,0≤x→x≤L→
 Bound (C*((x-y)*(x-y)))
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
 refine ⟨C3,hC3,?_⟩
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
 unfold C3 Bound at *
 grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.shared_triple_taylor_range
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution SmartCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem square_remainder_derivative (F:K→K)(y D L C:K)(_hC:0≤C)
 (hBound:∀x,0≤x→x≤L→Bound (C*((x-y)*(x-y))) (F x-F y-(x-y)*D)):
 DerivativeOn F y D L:=by
 intro xs hxs hx
 have hd:Conv (fun n=>xs n-y) 0:=by
   have h:=conv_sub _ _ _ _ hxs (conv_const y)
   have he:y-y=0:=by grind
   rwa[he] at h
 have hdn:Conv (fun n=> -(xs n-y)) 0:=by
   have h:=conv_neg _ _ hd
   have he: -(0:K)=0:=by grind
   rwa[he] at h
 have hp:=conv_posPart _ _ hd
 have hn:=conv_posPart _ _ hdn
 have h0:posPart (0:K)=0:=by unfold posPart;rw[if_pos (by grind)]
 rw[h0] at hp hn
 have hmag:Conv (fun n=>mag (xs n-y)) 0:=by
   have h:=conv_add _ _ _ _ hp hn
   have he:(fun n=>posPart (xs n-y)+posPart (-(xs n-y)))=(fun n=>mag (xs n-y)):=by funext n;exact (mag_eq _).symm
   have h0: (0:K)+0=0:=by grind
   rwa[he,h0] at h
 have hE:=conv_mul (fun _=>C) _ _ _ (conv_const C) hmag
 have h0:C*0=0:=by grind
 rw[h0] at hE
 apply conv_by_bound _ _ D hE
 intro n
 let d:=xs n-y
 let r:=F (xs n)-F y-d*D
 have hd0:d≠0:=by unfold d;have h:=(hx n).2.2;grind
 have hc:=Field.mul_inv_cancel hd0
 have hB:Bound (C*(d*d)) r:=hBound (xs n) (hx n).1 (hx n).2.1
 have he:(F (xs n)-F y)/(xs n-y)-D=r*d⁻¹:=by unfold r d;grind
 rw[he]
 change Bound (C*mag d) (r*d⁻¹)
 unfold mag Bound at *
 by_cases h:0≤d
 · rw[if_pos h]
   have hi:0≤d⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr h
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hB.1 hi
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hB.2 hi
   have hc1:(C*(d*d))*d⁻¹=C*d:=by calc
       _=(C*d)*(d*d⁻¹):=by grind
       _=_:=by rw[hc];grind
   have hc2:-(C*(d*d))*d⁻¹= -(C*d):=by grind
   rw[hc2] at h1;rw[hc1] at h2
   exact ⟨h1,h2⟩
 · rw[if_neg h]
   have hi:0≤-d⁻¹:=by
     by_cases hp:0<d⁻¹
     · have hh:=Field.IsOrdered.inv_pos_iff.mp hp;grind
     · grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hB.1 hi
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hB.2 hi
   have hc1:(C*(d*d))*(-d⁻¹)= -(C*d):=by calc
       _= -(C*d)*(d*d⁻¹):=by grind
       _=_:=by rw[hc];grind
   have hc2:-(C*(d*d))*(-d⁻¹)= C*d:=by grind
   rw[hc2] at h1;rw[hc1] at h2
   grind
theorem shared_triple_derivative (sup:SupExists (K:=K))(L y M:K)(hy:0≤y)(hyL:y≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→K)(hf:∀i j k,bounded M (f i j k)):
 DerivativeOn (fun x=>sharedTripleRange sup L x f) y (sharedTripleRange sup L y (sharedDiffRange f)) L:=by
 obtain ⟨C,hC,h⟩:=shared_triple_taylor_range sup L y M hy hyL hM f hf
 exact square_remainder_derivative _ _ _ _ C hC h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem count_poisson_common_cancellation (G H:Nat→K)(i j k:Nat):
 sharedDiffRange (fun i j k=>H (i+j)*G (i+k)) i j k=
   (H (i+j+1)-H (i+j))*(G (i+k+1)-G (i+k)):=by
 unfold sharedDiffRange
 dsimp only
 have h1:i+1+j=i+j+1:=by omega
 have h2:i+1+k=i+k+1:=by omega
 have h3:i+(j+1)=i+j+1:=by omega
 have h4:i+(k+1)=i+k+1:=by omega
 rw[h1,h2,h3,h4]
 grind
theorem shared_count_covariance_derivative (sup:SupExists (K:=K))(L y B:K)(hy:0≤y)(hyL:y≤L)(hB:0≤B)
 (G H:Nat→K)(hG:∀i,bounded B (G i))(hH:∀i,bounded B (H i)):
 DerivativeOn (fun x=>sharedTripleRange sup L x (fun i j k=>H (i+j)*G (i+k))) y
 (sharedTripleRange sup L y (fun i j k=>(H (i+j+1)-H (i+j))*(G (i+k+1)-G (i+k)))) L:=by
 have h:=shared_triple_derivative sup L y (B*B) hy hyL (OrderedRing.mul_nonneg hB hB) (fun i j k=>H (i+j)*G (i+k))
   (fun i j k=>bound_product _ _ _ _ hB hB (hH (i+j)) (hG (i+k)))
 have he:=funext (fun i=>funext (fun j=>funext (fun k=>count_poisson_common_cancellation G H i j k)))
 rwa[he] at h
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.shared_count_covariance_derivative
