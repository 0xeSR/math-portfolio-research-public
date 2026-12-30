import R141PoissonFiniteSecondOrderStein
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem series_value_tail_exact (sup:SupExists (K:=K))(lam L M:K)(hlam:0≤lam)(hLL:lam≤L)(hM:0≤M)(φ:Nat→K)
 (hφ:∀k,bounded M (φ k))(n:Nat)(hn:2*L≤((n+1:Nat):K)):
 Bound (2*weight L n*M) (SeriesValue sup lam φ-poissonPoly lam φ n):=by
 obtain ⟨a,ha,hTail⟩:=poisson_poly_converges sup lam L M hlam hLL hM φ hφ
 have he:=conv_unique _ _ _ ha (series_value_conv sup lam M hlam hM φ hφ)
 rw[←he];exact hTail n hn
theorem partition_partial_le (sup:SupExists (K:=K))(L:K)(hL:0≤L)(n:Nat):
 poissonPoly L (fun _=>1) n≤SeriesValue sup L (fun _=>1):=by
 have hCon:=series_value_conv sup L 1 hL (by grind) (fun _=>1) (fun _=>by unfold bounded;grind)
 have h:∀k,poissonPoly L (fun _=>1) n≤poissonPoly L (fun _=>1) (n+k):=by
   intro k;induction k with
   |zero=>exact Std.le_refl _
   |succ k ih=>
     unfold poissonPoly at *
     rw[Nat.add_succ,series_succ]
     have hh:=weight_nonneg L hL (n+k)
     grind
 exact conv_le (fun _=>poissonPoly L (fun _=>1) n) (fun k=>poissonPoly L (fun _=>1) (n+k)) _ _
   (conv_const _) (conv_reindex_ge _ _ hCon (fun k=>n+k) (fun k=>by omega)) h
theorem poly_uniform_coeff_diff (lam L d:K)(hlam:0≤lam)(hLL:lam≤L)(hd:0≤d)(f g:Nat→K)(n:Nat)
 (hfg:∀i,i<n→Bound d (f i-g i)):
 Bound (d*poissonPoly L (fun _=>1) n) (poissonPoly lam f n-poissonPoly lam g n):=by
 have hL:0≤L:=by grind
 have h:∀i,i<n→Bound (d*weight L i) (weight lam i*f i-weight lam i*g i):=by
   intro i hi
   have hW:=weight_nonneg lam hlam i
   have hWm:=weight_monotone lam L hlam hLL i
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hWm hd
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left (hfg i hi).1 hW
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (hfg i hi).2 hW
   unfold Bound;grind
 have hh:=series_bound (fun i=>weight lam i*f i-weight lam i*g i) (fun i=>d*weight L i) n h
 rw[series_sub,series_scale] at hh
 have he:series (weight L) n=poissonPoly L (fun _=>1) n:=by
   unfold poissonPoly
   congr 1;funext i;grind
 rwa[he] at hh
theorem normalized_value_bound_diff (sup:SupExists (K:=K))(lam d:K)(hlam:0≤lam)(hd:0≤d)(f g:Nat→K)
 (h:Bound d (SeriesValue sup lam f-SeriesValue sup lam g)):
 Bound d (PoissonExpectation sup lam f-PoissonExpectation sup lam g):=by
 let E:=SeriesValue sup lam (fun _=>1)
 have hE:1≤E:=partition_ge_one sup lam hlam
 have hI:0≤E⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hc:=Field.mul_inv_cancel (show E≠0 by grind)
 have hi:=OrderedRing.mul_le_mul_of_nonneg_right hE hI
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h.1 hI
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right h.2 hI
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left (show E⁻¹≤1 by grind) hd
 unfold PoissonExpectation Bound
 change -d≤SeriesValue sup lam f/E-SeriesValue sup lam g/E∧SeriesValue sup lam f/E-SeriesValue sup lam g/E≤d
 grind
theorem finite_count_uniform_domination (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M)(f:Nat→Nat→K)(g:Nat→K)
 (hf:∀i j,bounded M (f i j))(hg:∀j,bounded M (g j))(hConv:∀j,Conv (fun i=>f i j) (g j)):
 ∀eps,0<eps→∃N:Nat,∀i,N≤i→∀lam,0≤lam→lam≤L→
 Bound eps (PoissonExpectation sup lam (f i)-PoissonExpectation sup lam g):=by
 intro eps he
 let d:=eps*(3:K)⁻¹
 have h3p:0<(3:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hd:0<d:=OrderedRing.mul_pos he h3p
 have hc3:(3:K)*(3:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 let B:=SeriesValue sup L (fun _=>1)
 have hB:1≤B:=partition_ge_one sup L hL
 let δ:=d/B
 have hδ:0<δ:=by
   have hI:0<B⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have h:=OrderedRing.mul_pos hd hI
   unfold δ;grind
 have hcB:=Field.mul_inv_cancel (show B≠0 by grind)
 have hδB:δ*B=d:=by unfold δ;grind
 have hDec:=conv_mul _ (fun _=>M) _ _ (conv_mul (fun _=>(2:K)) _ 2 0 (conv_const _) (weight_decay sup L hL)) (conv_const _)
 have h0:2*(0:K)*M=0:=by grind
 rw[h0] at hDec
 obtain ⟨K0,hK0⟩:=hDec d hd
 obtain ⟨K1,hK1⟩:=arch_from_sup sup (2*L)
 let k:=max K0 K1
 have hTail:2*weight L k*M≤d:=by
   have h:=hK0 k (by unfold k;omega)
   unfold Bound at h
   grind
 have hk:2*L≤((k+1:Nat):K):=by
   have h:=nat_le (K:=K) (show K1≤k+1 by unfold k;omega)
   grind
 have hFinite:∃N:Nat,∀i,N≤i→∀j,j<k→Bound δ (f i j-g j):=by
   have hStep:∀j:Fin k,∃N:Nat,∀i,N≤i→Bound δ (f i j.val-g j.val):=fun j=>hConv j.val δ hδ
   have hF:=finite_eventually (fun j:Fin k=>fun i=>Bound δ (f i j.val-g j.val)) hStep
   obtain ⟨N,hN⟩:=hF
   exact ⟨N,fun i hi j hj=>hN i hi ⟨j,hj⟩⟩
 obtain ⟨N,hN⟩:=hFinite
 refine ⟨N,?_⟩
 intro i hi lam hlam hlamL
 have hT1:=series_value_tail_exact sup lam L M hlam hlamL hM (f i) (hf i) k hk
 have hT2:=series_value_tail_exact sup lam L M hlam hlamL hM g hg k hk
 have h1:=bound_relax _ _ _ hT1 hTail
 have h2:=bound_relax _ _ _ hT2 hTail
 have hF:=poly_uniform_coeff_diff lam L δ hlam hlamL (by grind) (f i) g k (fun j hj=>hN i hi j hj)
 have hFB:=OrderedRing.mul_le_mul_of_nonneg_left (partition_partial_le sup L hL k) (show 0≤δ by grind)
 change δ*poissonPoly L (fun _=>1) k≤δ*B at hFB
 rw[hδB] at hFB
 have h3:=bound_relax _ _ _ hF hFB
 have hSum:=bound_sub _ _ _ _ (bound_add _ _ _ _ h1 h3) h2
 have hS:Bound eps (SeriesValue sup lam (f i)-SeriesValue sup lam g):=by unfold Bound at *;unfold d at *;grind
 exact normalized_value_bound_diff sup lam eps hlam (by grind) _ _ hS
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.finite_count_uniform_domination
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem param_count_uniform_domination (sup:SupExists (K:=K)){T:Type}(L M:K)(hL:0≤L)(hM:0≤M)(f:Nat→T→Nat→K)(g:T→Nat→K)
 (hf:∀i t j,bounded M (f i t j))(hg:∀t j,bounded M (g t j))
 (hConv:∀j eps,0<eps→∃N:Nat,∀i,N≤i→∀t,Bound eps (f i t j-g t j)):
 ∀eps,0<eps→∃N:Nat,∀i,N≤i→∀t lam,0≤lam→lam≤L→
 Bound eps (PoissonExpectation sup lam (f i t)-PoissonExpectation sup lam (g t)):=by
 intro eps he
 let d:=eps*(3:K)⁻¹
 have h3p:0<(3:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hd:0<d:=OrderedRing.mul_pos he h3p
 have hc3:(3:K)*(3:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 let B:=SeriesValue sup L (fun _=>1)
 have hB:1≤B:=partition_ge_one sup L hL
 let δ:=d/B
 have hδ:0<δ:=by
   have hI:0<B⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have h:=OrderedRing.mul_pos hd hI
   unfold δ;grind
 have hcB:=Field.mul_inv_cancel (show B≠0 by grind)
 have hδB:δ*B=d:=by unfold δ;grind
 have hDec:=conv_mul _ (fun _=>M) _ _ (conv_mul (fun _=>(2:K)) _ 2 0 (conv_const _) (weight_decay sup L hL)) (conv_const _)
 have h0:2*(0:K)*M=0:=by grind
 rw[h0] at hDec
 obtain ⟨K0,hK0⟩:=hDec d hd
 obtain ⟨K1,hK1⟩:=arch_from_sup sup (2*L)
 let k:=max K0 K1
 have hTail:2*weight L k*M≤d:=by
   have h:=hK0 k (by unfold k;omega)
   unfold Bound at h
   grind
 have hk:2*L≤((k+1:Nat):K):=by
   have h:=nat_le (K:=K) (show K1≤k+1 by unfold k;omega)
   grind
 have hFinite:∃N:Nat,∀i,N≤i→∀t j,j<k→Bound δ (f i t j-g t j):=by
   have hStep:∀j:Fin k,∃N:Nat,∀i,N≤i→∀t,Bound δ (f i t j.val-g t j.val):=fun j=>hConv j.val δ hδ
   have hF:=finite_eventually (fun j:Fin k=>fun i=>∀t,Bound δ (f i t j.val-g t j.val)) hStep
   obtain ⟨N,hN⟩:=hF
   exact ⟨N,fun i hi t j hj=>hN i hi ⟨j,hj⟩ t⟩
 obtain ⟨N,hN⟩:=hFinite
 refine ⟨N,?_⟩
 intro i hi t lam hlam hlamL
 have hT1:=series_value_tail_exact sup lam L M hlam hlamL hM (f i t) (hf i t) k hk
 have hT2:=series_value_tail_exact sup lam L M hlam hlamL hM (g t) (hg t) k hk
 have h1:=bound_relax _ _ _ hT1 hTail
 have h2:=bound_relax _ _ _ hT2 hTail
 have hF:=poly_uniform_coeff_diff lam L δ hlam hlamL (by grind) (f i t) (g t) k (fun j hj=>hN i hi t j hj)
 have hFB:=OrderedRing.mul_le_mul_of_nonneg_left (partition_partial_le sup L hL k) (show 0≤δ by grind)
 change δ*poissonPoly L (fun _=>1) k≤δ*B at hFB
 rw[hδB] at hFB
 have h3:=bound_relax _ _ _ hF hFB
 have hSum:=bound_sub _ _ _ _ (bound_add _ _ _ _ h1 h3) h2
 have hS:Bound eps (SeriesValue sup lam (f i t)-SeriesValue sup lam (g t)):=by unfold Bound at *;unfold d at *;grind
 exact normalized_value_bound_diff sup lam eps hlam (by grind) _ _ hS
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.param_count_uniform_domination
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem triple_count_uniform_domination (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→Nat→K)(g:Nat→Nat→Nat→K)
 (hf:∀n i j k,bounded M (f n i j k))(hg:∀i j k,bounded M (g i j k))
 (hConv:∀i j k,Conv (fun n=>f n i j k) (g i j k)):
 ∀eps,0<eps→∃N:Nat,∀n,N≤n→∀u,0≤u→u≤L→
 Bound eps (sharedTripleRange sup L u (f n)-sharedTripleRange sup L u g):=by
 let T:Type:={u:K // 0≤u∧u≤L}
 let F:=fun n (u:T) i j=>PoissonExpectation sup (L-u.val) (f n i j)
 let G:=fun (u:T) i j=>PoissonExpectation sup (L-u.val) (g i j)
 have hF:∀n (u:T) i j,bounded M (F n u i j):=by
   intro n u i j
   exact poisson_expectation_bound sup _ M (by have h:=u.property;grind) hM _ (hf n i j)
 have hG:∀(u:T) i j,bounded M (G u i j):=by
   intro u i j
   exact poisson_expectation_bound sup _ M (by have h:=u.property;grind) hM _ (hg i j)
 have hInner:∀i j eps,0<eps→∃N:Nat,∀n,N≤n→∀u:T,Bound eps (F n u i j-G u i j):=by
   intro i j eps he
   obtain ⟨N,hN⟩:=finite_count_uniform_domination sup L M hL hM (fun n=>f n i j) (g i j) (fun n=>hf n i j) (hg i j) (hConv i j) eps he
   exact ⟨N,fun n hn u=>hN n hn (L-u.val) (by have h:=u.property;grind) (by have h:=u.property;grind)⟩
 let A:=fun n (u:T) i=>PoissonExpectation sup (L-u.val) (F n u i)
 let B:=fun (u:T) i=>PoissonExpectation sup (L-u.val) (G u i)
 have hA:∀n (u:T) i,bounded M (A n u i):=by
   intro n u i
   exact poisson_expectation_bound sup _ M (by have h:=u.property;grind) hM _ (hF n u i)
 have hB:∀(u:T) i,bounded M (B u i):=by
   intro u i
   exact poisson_expectation_bound sup _ M (by have h:=u.property;grind) hM _ (hG u i)
 have hMid:∀i eps,0<eps→∃N:Nat,∀n,N≤n→∀u:T,Bound eps (A n u i-B u i):=by
   intro i eps he
   obtain ⟨N,hN⟩:=param_count_uniform_domination sup L M hL hM (fun n u=>F n u i) (fun u=>G u i)
     (fun n u=>hF n u i) (fun u=>hG u i) (hInner i) eps he
   exact ⟨N,fun n hn u=>hN n hn u (L-u.val) (by have h:=u.property;grind) (by have h:=u.property;grind)⟩
 intro eps he
 obtain ⟨N,hN⟩:=param_count_uniform_domination sup L M hL hM A B hA hB hMid eps he
 refine ⟨N,?_⟩
 intro n hn u hu huL
 exact hN n hn ⟨u,hu,huL⟩ u hu huL
theorem shared_triple_integral_limit (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→Nat→K)(g:Nat→Nat→Nat→K)
 (hf:∀n i j k,bounded M (f n i j k))(hg:∀i j k,bounded M (g i j k))
 (hConv:∀i j k,Conv (fun n=>f n i j k) (g i j k)):
 Conv (fun n=>sharedTripleRange sup L L (f n)-sharedTripleRange sup L 0 (f n))
   (sharedTripleRange sup L L g-sharedTripleRange sup L 0 g)∧
 Conv (leftSums (fun u=>sharedTripleRange sup L u (sharedDiffRange g)) L)
   (sharedTripleRange sup L L g-sharedTripleRange sup L 0 g):=by
 have h:=triple_count_uniform_domination sup L M hL hM f g hf hg hConv
 have h1:Conv (fun n=>sharedTripleRange sup L L (f n)) (sharedTripleRange sup L L g):=by
   intro eps he;obtain ⟨N,hN⟩:=h eps he
   exact ⟨N,fun n hn=>hN n hn L hL (Std.le_refl _)⟩
 have h0:Conv (fun n=>sharedTripleRange sup L 0 (f n)) (sharedTripleRange sup L 0 g):=by
   intro eps he;obtain ⟨N,hN⟩:=h eps he
   exact ⟨N,fun n hn=>hN n hn 0 (by grind) hL⟩
 exact ⟨conv_sub _ _ _ _ h1 h0,shared_triple_integral sup L M hL hM g hg⟩
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.triple_count_uniform_domination
#print axioms R141PoissonAnalytic.shared_triple_integral_limit
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem shared_diff_uniform_domination (sup:SupExists (K:=K))(L M:K)(hL:0≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→Nat→K)(g:Nat→Nat→Nat→K)
 (hf:∀n i j k,bounded M (f n i j k))(hg:∀i j k,bounded M (g i j k))
 (hConv:∀i j k,Conv (fun n=>f n i j k) (g i j k)):
 ∀eps,0<eps→∃N:Nat,∀n,N≤n→∀u,0≤u→u≤L→
 Bound eps (sharedTripleRange sup L u (sharedDiffRange (f n))-sharedTripleRange sup L u (sharedDiffRange g)):=by
 apply triple_count_uniform_domination sup L (6*M) hL (by grind)
 · intro n i j k
   have h1:=bound_sub _ _ _ _ (hf n (i+1) j k) (hf n i j k)
   have h2:=bound_sub _ _ _ _ (hf n i (j+1) k) (hf n i j k)
   have h3:=bound_sub _ _ _ _ (hf n i j (k+1)) (hf n i j k)
   have h:=bound_sub _ _ _ _ (bound_sub _ _ _ _ h1 h2) h3
   unfold sharedDiffRange Bound bounded at *
   grind
 · intro i j k
   have h1:=bound_sub _ _ _ _ (hg (i+1) j k) (hg i j k)
   have h2:=bound_sub _ _ _ _ (hg i (j+1) k) (hg i j k)
   have h3:=bound_sub _ _ _ _ (hg i j (k+1)) (hg i j k)
   have h:=bound_sub _ _ _ _ (bound_sub _ _ _ _ h1 h2) h3
   unfold sharedDiffRange Bound bounded at *
   grind
 · intro i j k
   exact conv_sub _ _ _ _
      (conv_sub _ _ _ _ (conv_sub _ _ _ _ (hConv (i+1) j k) (hConv i j k))
        (conv_sub _ _ _ _ (hConv i (j+1) k) (hConv i j k)))
      (conv_sub _ _ _ _ (hConv i j (k+1)) (hConv i j k))
end R141PoissonAnalytic
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
-- Mark spaces and actual finite weights may vary with approximation scale.
-- Tuple-integral convergence is the explicit geometric/measure-theoretic
-- interface; the countable Poisson mixture is discharged here.
theorem finite_mark_expectations_converge {S:Type}(sup:SupExists (K:=K))(m:Nat→Nat)
 (p:(n:Nat)→Fin (m n)→K)(ins:(n:Nat)→S→Fin (m n)→S)(s:S)(L M:K)(hL:0≤L)(hM:0≤M)
 (hp:∀n,R141Polar.sumV (p n)=1)(hp0:∀n i,0≤p n i)
 (f:Nat→S→K)(hf:∀n z,bounded M (f n z))(g:Nat→K)(hg:∀k,bounded M (g k))
 (hTuple:∀k,Conv (fun n=>iterStep (markStep (p n) (ins n)) k (f n) s) (g k)):
 Conv (fun n=>markedSingle sup (p n) (ins n) s L (f n)) (PoissonExpectation sup L g):=by
 have h:=finite_count_uniform_domination sup L M hL hM
   (fun n k=>iterStep (markStep (p n) (ins n)) k (f n) s) g
   (fun n k=>iterStep_bound (p n) (ins n) (hp n) (hp0 n) k (f n) M (hf n) s) hg hTuple
 intro eps he
 obtain ⟨N,hN⟩:=h eps he
 exact ⟨N,fun n hn=>hN n hn L hL (Std.le_refl _)⟩
theorem finite_mark_normal_bound_limit {S:Type}(sup:SupExists (K:=K))(m:Nat→Nat)
 (p:(n:Nat)→Fin (m n)→K)(ins:(n:Nat)→S→Fin (m n)→S)(s:S)(L M:K)(hL:0≤L)(hM:0≤M)
 (hp:∀n,R141Polar.sumV (p n)=1)(hp0:∀n i,0≤p n i)
 (f:Nat→S→K)(hf:∀n z,bounded M (f n z))(g:Nat→K)(hg:∀k,bounded M (g k))
 (hTuple:∀k,Conv (fun n=>iterStep (markStep (p n) (ins n)) k (f n) s) (g k))
 (budget:Nat→K)(B target:K)(hBudget:Conv budget B)
 (hFinite:∀n,Bound (budget n) (markedSingle sup (p n) (ins n) s L (f n)-target)):
 Bound B (PoissonExpectation sup L g-target):=by
 have h:=finite_mark_expectations_converge sup m p ins s L M hL hM hp hp0 f hf g hg hTuple
 have hE:=conv_sub _ _ _ _ h (conv_const target)
 exact ⟨conv_le (fun n=> -budget n) _ _ _ (conv_neg _ _ hBudget) hE (fun n=>(hFinite n).1),
   conv_le _ budget _ _ hE hBudget (fun n=>(hFinite n).2)⟩
end R141PoissonMarked
#print axioms R141PoissonAnalytic.shared_diff_uniform_domination
#print axioms R141PoissonMarked.finite_mark_expectations_converge
#print axioms R141PoissonMarked.finite_mark_normal_bound_limit
