import R141PoissonFiniteMarked
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem poisson_expectation_mono (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)(f g:Nat→K)
 (hf:∀k,bounded M (f k))(hg:∀k,bounded M (g k))(hfg:∀k,f k≤g k):
 PoissonExpectation sup lam f≤PoissonExpectation sup lam g:=by
 have hF:=series_value_conv sup lam M hlam hM f hf
 have hG:=series_value_conv sup lam M hlam hM g hg
 have h:=conv_le _ _ _ _ hF hG (fun n=>by
   unfold poissonPoly series
   apply R141Packing.sum_le
   intro i
   exact OrderedRing.mul_le_mul_of_nonneg_left (hfg i.val) (weight_nonneg lam hlam i.val))
 have hP:=partition_ge_one sup lam hlam
 have hI:0≤(SeriesValue sup lam (fun _=>1))⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right h hI
 unfold PoissonExpectation
 grind
theorem shared_triple_mono (sup:SupExists (K:=K))(L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)(f g:Nat→Nat→Nat→K)
 (hf:∀i j k,bounded M (f i j k))(hg:∀i j k,bounded M (g i j k))(hfg:∀i j k,f i j k≤g i j k):
 sharedTripleRange sup L u f≤sharedTripleRange sup L u g:=by
 have hB:0≤L-u:=by grind
 unfold sharedTripleRange
 apply poisson_expectation_mono sup u M hu hM
 · intro i;apply poisson_expectation_bound sup (L-u) M hB hM
   intro j;exact poisson_expectation_bound sup (L-u) M hB hM _ (hf i j)
 · intro i;apply poisson_expectation_bound sup (L-u) M hB hM
   intro j;exact poisson_expectation_bound sup (L-u) M hB hM _ (hg i j)
 · intro i;apply poisson_expectation_mono sup (L-u) M hB hM
   · intro j;exact poisson_expectation_bound sup (L-u) M hB hM _ (hf i j)
   · intro j;exact poisson_expectation_bound sup (L-u) M hB hM _ (hg i j)
   · intro j;exact poisson_expectation_mono sup (L-u) M hB hM _ _ (hf i j) (hg i j) (hfg i j)
theorem shared_triple_zero_diff_constant (sup:SupExists (K:=K))(L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)
 (f:Nat→Nat→Nat→K)(hf:∀i j k,bounded M (f i j k))(hz:∀i j k,sharedDiffRange f i j k=0):
 sharedTripleRange sup L u f=sharedTripleRange sup L 0 f:=by
 let F:=fun t=>sharedTripleRange sup L t f
 let D:=fun t=>sharedTripleRange sup L t (sharedDiffRange f)
 have hL:0≤L:=by grind
 have h:=riemann_taylor_integral sup F D u (UniformSharedBudget sup L M) hu (uniform_shared_budget_nonneg sup L M hL hM) (by
   intro a b ha hau hb hbu
   exact shared_triple_taylor_uniform sup L b M hb (by grind) hM f hf a ha (by grind))
 have hD:∀t,0≤t→t≤u→D t=0:=by
   intro t ht htu
   unfold D sharedTripleRange
   have he:sharedDiffRange f=(fun _ _ _=>0):=funext (fun i=>funext (fun j=>funext (hz i j)))
   rw[he]
   have h1:(fun i j:Nat=>PoissonExpectation sup (L-t) (fun _=>0))=(fun _ _=>0):=by
     funext i j;exact poisson_expectation_const sup (L-t) 0 (by grind)
   have h2:(fun i:Nat=>PoissonExpectation sup (L-t) (fun _=>0))=(fun _=>0):=by
     funext i;exact poisson_expectation_const sup (L-t) 0 (by grind)
   change PoissonExpectation sup t (fun i=>PoissonExpectation sup (L-t) (fun j=>PoissonExpectation sup (L-t) (fun _=>0)))=0
   have he2:∀i:Nat,PoissonExpectation sup (L-t) (fun j:Nat=>PoissonExpectation sup (L-t) (fun _=>0))=0:=by
     intro i;rw[h2];exact poisson_expectation_const sup (L-t) 0 (by grind)
   have he3:(fun i:Nat=>PoissonExpectation sup (L-t) (fun j:Nat=>PoissonExpectation sup (L-t) (fun _=>0)))=(fun _=>0):=funext he2
   rw[he3];exact poisson_expectation_const sup t 0 ht
 have hSum:∀n,leftSums D u n=0:=by
   intro n
   unfold leftSums
   let d:=u/((n+1:Nat):K)
   have hn:0<((n+1:Nat):K):=cast_succ_positive n
   have hnI:0≤((n+1:Nat):K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
   have hd:0≤d:=by have h:=OrderedRing.mul_nonneg hu hnI;unfold d;grind
   have hc:=Field.mul_inv_cancel (show ((n+1:Nat):K)≠0 by grind)
   have he:((n+1:Nat):K)*d=u:=by unfold d;grind
   change series (fun j=>d*D ((j:K)*d)) (n+1)=0
   unfold series
   have hz:(fun i:Fin (n+1)=>d*D ((i.val:K)*d))=(fun _=>0):=by
     funext i
     have h1:=OrderedRing.mul_nonneg (nat_nonnegative (K:=K) i.val) hd
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right (nat_le (K:=K) (show i.val≤n+1 by omega)) hd
     rw[he] at h2
     rw[hD _ h1 h2];grind
   rw[hz,R141Packing.sum_zero]
 have hEq:(leftSums D u)=(fun _=>0):=funext hSum
 rw[hEq] at h
 have ht:=conv_unique _ _ _ h (conv_const (0:K))
 unfold F at ht
 grind
end R141PoissonAnalytic
#print axioms R141PoissonAnalytic.shared_triple_zero_diff_constant
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem markStep_mono {S:Type}{m:Nat}(p:Fin m→K)(a:S→Fin m→S)(hp0:∀i,0≤p i)
 (f g:S→K)(h:∀s,f s≤g s):∀s,markStep p a f s≤markStep p a g s:=by
 intro s;unfold markStep
 exact R141Packing.sum_le _ _ (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (h (a s i)) (hp0 i))
theorem iterStep_mono {S:Type}{m:Nat}(p:Fin m→K)(a:S→Fin m→S)(hp0:∀i,0≤p i)
 (n:Nat)(f g:S→K)(h:∀s,f s≤g s):∀s,iterStep (markStep p a) n f s≤iterStep (markStep p a) n g s:=by
 induction n with
 |zero=>exact h
 |succ n ih=>exact markStep_mono p a hp0 _ _ ih
theorem markedCoupled_mono {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)
 (f g:S×S→K)(hf:∀s,bounded M (f s))(hg:∀s,bounded M (g s))(hfg:∀s,f s≤g s):
 markedCoupled sup p ins s L u f≤markedCoupled sup p ins s L u g:=by
 unfold markedCoupled
 apply shared_triple_mono sup L u M hu huL hM
 · exact mark_coefficients_bound p ins s hp hp0 f M hf
 · exact mark_coefficients_bound p ins s hp hp0 g M hg
 · intro i j k
   unfold markCoefficients
   exact iterStep_mono p (sharedAction ins) hp0 i _ _ (iterStep_mono p (leftAction ins) hp0 j _ _ (iterStep_mono p (rightAction ins) hp0 k f g hfg)) s
theorem marked_marginal_left {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)
 (H:S→K)(hH:∀s,bounded M (H s)):
 markedCoupled sup p ins (s,s) L u (fun z=>H z.1)=markedSingle sup p ins s L H:=by
 let f:=fun z:S×S=>H z.1
 have hF:∀z,bounded M (f z):=fun z=>hH z.1
 have hL:0≤L:=by grind
 have hz:markDiff p ins f=(fun _=>0):=by
   funext z
   have he:markStep p (sharedAction ins) f z=markStep p (leftAction ins) f z:=rfl
   have he2:markStep p (rightAction ins) f z=f z:=by
     unfold markStep rightAction f
     change R141Polar.sumV (fun i=>p i*H z.1)=H z.1
     have he:(fun i=>p i*H z.1)=(fun i=>H z.1*p i):=by funext i;grind
     rw[he,R141Polar.sumV_scale,hp];grind
   unfold markDiff;rw[he,he2];grind
 have hCoeff:∀i j k,sharedDiffRange (markCoefficients p ins (s,s) f) i j k=0:=by
   rw[marked_shared_diff p ins (s,s) hIns f,hz]
   intro i j k;unfold markCoefficients
   have hzero:∀(a:(S×S)→Fin m→(S×S))(n:Nat),iterStep (markStep p a) n (fun _=>0)=(fun _=>0):=by
     intro a n;induction n with
     |zero=>rfl
     |succ n ih=>simp only[iterStep,ih];exact markStep_const p a hp 0
   rw[hzero,hzero,hzero]
 have h:=shared_triple_zero_diff_constant sup L u M hu huL hM _ (mark_coefficients_bound p ins (s,s) hp hp0 f M hF) hCoeff
 have h2:=shared_triple_zero_diff_constant sup L L M hL (Std.le_refl _) hM _ (mark_coefficients_bound p ins (s,s) hp hp0 f M hF) hCoeff
 have hEnd:=marked_endpoints sup p ins s hp hp0 L (M+1) hL (by grind) H (fun _=>1)
   (fun s=>bound_relax _ _ _ (hH s) (by grind)) (fun _=>by unfold bounded;grind)
 have he:(fun z:S×S=>H z.1*(1:K))=f:=by funext z;unfold f;grind
 have he2:(fun z:S=>H z*(1:K))=H:=by funext z;grind
 rw[he,he2] at hEnd
 unfold markedCoupled at hEnd ⊢
 exact h.trans (h2.symm.trans hEnd.1)
theorem marked_marginal_right {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)
 (H:S→K)(hH:∀s,bounded M (H s)):
 markedCoupled sup p ins (s,s) L u (fun z=>H z.2)=markedSingle sup p ins s L H:=by
 let f:=fun z:S×S=>H z.2
 have hF:∀z,bounded M (f z):=fun z=>hH z.2
 have hL:0≤L:=by grind
 have hz:markDiff p ins f=(fun _=>0):=by
   funext z
   have he:markStep p (sharedAction ins) f z=markStep p (rightAction ins) f z:=rfl
   have he2:markStep p (leftAction ins) f z=f z:=by
     unfold markStep leftAction f
     change R141Polar.sumV (fun i=>p i*H z.2)=H z.2
     have he:(fun i=>p i*H z.2)=(fun i=>H z.2*p i):=by funext i;grind
     rw[he,R141Polar.sumV_scale,hp];grind
   unfold markDiff;rw[he,he2];grind
 have hCoeff:∀i j k,sharedDiffRange (markCoefficients p ins (s,s) f) i j k=0:=by
   rw[marked_shared_diff p ins (s,s) hIns f,hz]
   intro i j k;unfold markCoefficients
   have hzero:∀(a:(S×S)→Fin m→(S×S))(n:Nat),iterStep (markStep p a) n (fun _=>0)=(fun _=>0):=by
     intro a n;induction n with
     |zero=>rfl
     |succ n ih=>simp only[iterStep,ih];exact markStep_const p a hp 0
   rw[hzero,hzero,hzero]
 have h:=shared_triple_zero_diff_constant sup L u M hu huL hM _ (mark_coefficients_bound p ins (s,s) hp hp0 f M hF) hCoeff
 have h2:=shared_triple_zero_diff_constant sup L L M hL (Std.le_refl _) hM _ (mark_coefficients_bound p ins (s,s) hp hp0 f M hF) hCoeff
 have hEnd:=marked_endpoints sup p ins s hp hp0 L (M+1) hL (by grind) (fun _=>1) H
   (fun _=>by unfold bounded;grind) (fun s=>bound_relax _ _ _ (hH s) (by grind))
 have he:(fun z:S×S=>(1:K)*H z.2)=f:=by funext z;unfold f;grind
 have he2:(fun z:S=>(1:K)*H z)=H:=by funext z;grind
 rw[he,he2] at hEnd
 unfold markedCoupled at hEnd ⊢
 exact h.trans (h2.symm.trans hEnd.1)
end R141PoissonMarked
#print axioms R141PoissonMarked.marked_marginal_left
#print axioms R141PoissonMarked.marked_marginal_right
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem shared_triple_sub (sup:SupExists (K:=K))(L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)(f g:Nat→Nat→Nat→K)
 (hf:∀i j k,bounded M (f i j k))(hg:∀i j k,bounded M (g i j k)):
 sharedTripleRange sup L u (fun i j k=>f i j k-g i j k)=sharedTripleRange sup L u f-sharedTripleRange sup L u g:=by
 let a:=L-u
 have ha:0≤a:=by grind
 let F:=fun i j=>PoissonExpectation sup a (f i j)
 let G:=fun i j=>PoissonExpectation sup a (g i j)
 let P:=fun i=>PoissonExpectation sup a (F i)
 let Q:=fun i=>PoissonExpectation sup a (G i)
 have hF:∀i j,bounded M (F i j):=fun i j=>poisson_expectation_bound sup a M ha hM _ (hf i j)
 have hG:∀i j,bounded M (G i j):=fun i j=>poisson_expectation_bound sup a M ha hM _ (hg i j)
 have hP:∀i,bounded M (P i):=fun i=>poisson_expectation_bound sup a M ha hM _ (hF i)
 have hQ:∀i,bounded M (Q i):=fun i=>poisson_expectation_bound sup a M ha hM _ (hG i)
 have he:∀i j,PoissonExpectation sup a (fun k=>f i j k-g i j k)=F i j-G i j:=
    fun i j=>poisson_expectation_sub sup a M ha hM _ _ (hf i j) (hg i j)
 have he2:(fun i=>PoissonExpectation sup a (fun j=>PoissonExpectation sup a (fun k=>f i j k-g i j k)))=(fun i=>P i-Q i):=by
   funext i
   have hh:(fun j=>PoissonExpectation sup a (fun k=>f i j k-g i j k))=(fun j=>F i j-G i j):=funext (he i)
   rw[hh];exact poisson_expectation_sub sup a M ha hM _ _ (hF i) (hG i)
 change PoissonExpectation sup u (fun i=>PoissonExpectation sup a (fun j=>PoissonExpectation sup a (fun k=>f i j k-g i j k)))=
   PoissonExpectation sup u P-PoissonExpectation sup u Q
 rw[he2,poisson_expectation_sub sup u M hu hM _ _ hP hQ]
end R141PoissonAnalytic
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem markedCoupled_sub {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L u M N:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)(hN:0≤N)
 (f g:S×S→K)(hf:∀s,bounded M (f s))(hg:∀s,bounded N (g s)):
 markedCoupled sup p ins s L u (fun z=>f z-g z)=markedCoupled sup p ins s L u f-markedCoupled sup p ins s L u g:=by
 unfold markedCoupled
 have he:markCoefficients p ins s (fun z=>f z-g z)=(fun i j k=>markCoefficients p ins s f i j k-markCoefficients p ins s g i j k):=
   funext (fun i=>funext (fun j=>funext (mark_coefficients_sub p ins s f g i j)))
 rw[he]
 apply shared_triple_sub sup L u (M+N) hu huL (by grind)
 · intro i j k
   exact bound_relax _ _ _ (mark_coefficients_bound p ins s hp hp0 f M hf i j k) (by grind)
 · intro i j k
   exact bound_relax _ _ _ (mark_coefficients_bound p ins s hp hp0 g N hg i j k) (by grind)
theorem markedCoupled_add {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L u M N:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)(hN:0≤N)
 (f g:S×S→K)(hf:∀s,bounded M (f s))(hg:∀s,bounded N (g s)):
 markedCoupled sup p ins s L u (fun z=>f z+g z)=markedCoupled sup p ins s L u f+markedCoupled sup p ins s L u g:=by
 have hfg:∀z,bounded (M+N) (f z+g z):=fun z=>bound_add _ _ _ _ (hf z) (hg z)
 have h:=markedCoupled_sub sup p ins s hp hp0 L u (M+N) N hu huL (by grind) hN (fun z=>f z+g z) g hfg hg
 have he:(fun z=>f z+g z-g z)=f:=by funext z;grind
 rw[he] at h
 grind
end R141PoissonMarked
#print axioms R141PoissonMarked.markedCoupled_add
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem riemann_upper (F:K→K)(L A B:K)(hL:0≤L)(hBound:∀x,0≤x→x≤L→F x≤B)
 (hConv:Conv (leftSums F L) A):A≤L*B:=by
 apply conv_le (leftSums F L) (fun _=>L*B) _ _ hConv (conv_const _)
 intro n
 let h:=L/((n+1:Nat):K)
 have hn:0<((n+1:Nat):K):=cast_succ_positive n
 have hi:0≤((n+1:Nat):K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have h0:0≤h:=by unfold h;have hh:=OrderedRing.mul_nonneg hL hi;grind
 have hc:=Field.mul_inv_cancel (show ((n+1:Nat):K)≠0 by grind)
 have he:((n+1:Nat):K)*h=L:=by unfold h;grind
 have hS:=R141Packing.sum_le (fun i:Fin (n+1)=>h*F ((i.val:K)*h)) (fun _=>h*B) (fun i=>by
   have h1:=OrderedRing.mul_nonneg (nat_nonnegative (K:=K) i.val) h0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right (nat_le (K:=K) (show i.val≤n+1 by omega)) h0
   rw[he] at h2
   exact OrderedRing.mul_le_mul_of_nonneg_left (hBound _ h1 h2) h0)
 rw[R141Packing.sum_const] at hS
 unfold leftSums series
 change R141Polar.sumV (fun i:Fin (n+1)=>h*F ((i.val:K)*h))≤L*B
 have hEq:((n+1:Nat):K)*(h*B)=L*B:=by calc
   _=(((n+1:Nat):K)*h)*B:=by grind
   _=_:=by rw[he]
 rwa[hEq] at hS
end R141PoissonAnalytic
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def markEnergy {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(G:S→K)(z:S):K:=
 R141Polar.sumV (fun i=>p i*((G (ins z i)-G z)*(G (ins z i)-G z)))
def markCross {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(G:S→K)(z:S×S):K:=
 R141Polar.sumV (fun i=>p i*((G (ins z.1 i)-G z.1)*(G (ins z.2 i)-G z.2)))
theorem weighted_mark_bound {m:Nat}(p:Fin m→K)(hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)
 (f:Fin m→K)(B:K)(hf:∀i,bounded B (f i)):bounded B (R141Polar.sumV (fun i=>p i*f i)):=by
 have hlo:=R141Packing.sum_le (fun i=>p i*(-B)) (fun i=>p i*f i) (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hf i).1 (hp0 i))
 have hhi:=R141Packing.sum_le (fun i=>p i*f i) (fun i=>p i*B) (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hf i).2 (hp0 i))
 have he:(fun i=>p i*(-B))=(fun i=>(-B)*p i):=by funext i;grind
 have he':(fun i=>p i*B)=(fun i=>B*p i):=by funext i;grind
 rw[he,R141Polar.sumV_scale,hp] at hlo;rw[he',R141Polar.sumV_scale,hp] at hhi
 unfold bounded;grind
theorem mark_energy_bound {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(G:S→K)(M:K)(hM:0≤M)(hG:∀s,bounded M (G s)):
 ∀s,bounded ((2*M)*(2*M)) (markEnergy p ins G s):=by
 intro s;unfold markEnergy
 apply weighted_mark_bound p hp hp0
 intro i
 have h:=bound_sub _ _ _ _ (hG (ins s i)) (hG s)
 have h':Bound (2*M) (G (ins s i)-G s):=by unfold Bound at *;grind
 exact bound_product _ _ _ _ (by grind) (by grind) h' h'
theorem mark_cross_bound {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(G:S→K)(M:K)(hM:0≤M)(hG:∀s,bounded M (G s)):
 ∀z,bounded ((2*M)*(2*M)) (markCross p ins G z):=by
 intro z;unfold markCross
 apply weighted_mark_bound p hp hp0
 intro i
 have h:=bound_sub _ _ _ _ (hG (ins z.1 i)) (hG z.1)
 have h2:=bound_sub _ _ _ _ (hG (ins z.2 i)) (hG z.2)
 have h':Bound (2*M) (G (ins z.1 i)-G z.1):=by unfold Bound at *;grind
 have h2':Bound (2*M) (G (ins z.2 i)-G z.2):=by unfold Bound at *;grind
 exact bound_product _ _ _ _ (by grind) (by grind) h' h2'
theorem mark_cross_le_energy {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(hp0:∀i,0≤p i)(G:S→K)(z:S×S):
 markCross p ins G z+markCross p ins G z≤markEnergy p ins G z.1+markEnergy p ins G z.2:=by
 unfold markCross markEnergy
 rw[←R141Polar.sumV_add,←R141Polar.sumV_add]
 apply R141Packing.sum_le
 intro i
 let a:=G (ins z.1 i)-G z.1
 let b:=G (ins z.2 i)-G z.2
 have h:0≤(a-b)*(a-b):=by rw[←mag_sq];exact OrderedRing.mul_nonneg (mag_nonneg _) (mag_nonneg _)
 have hh: a*b+a*b≤a*a+b*b:=by grind
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hh (hp0 i)
 change p i*(a*b)+p i*(a*b)≤p i*(a*a)+p i*(b*b)
 grind
theorem finite_marked_poisson_poincare {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L M:K)(hL:0≤L)(hM:0≤M)(G:S→K)(hG:∀s,bounded M (G s)):
 markedSingle sup p ins s L (fun z=>G z*G z)-(markedSingle sup p ins s L G)*(markedSingle sup p ins s L G)≤
 L*markedSingle sup p ins s L (markEnergy p ins G):=by
 let B:K:=(2*M)*(2*M)
 have hB:0≤B:=OrderedRing.mul_nonneg (by grind) (by grind)
 let C:=markCross p ins G
 let D:=markEnergy p ins G
 let F:=fun u=>markedCoupled sup p ins (s,s) L u C
 let E:=markedSingle sup p ins s L D
 have hC:∀z,bounded B (C z):=mark_cross_bound p ins hp hp0 G M hM hG
 have hD:∀z,bounded B (D z):=mark_energy_bound p ins hp hp0 G M hM hG
 have hPoint:∀u,0≤u→u≤L→F u≤E:=by
   intro u hu huL
   have h1:=markedCoupled_mono sup p ins (s,s) hp hp0 L u (B+B) hu huL (by grind)
     (fun z=>C z+C z) (fun z=>D z.1+D z.2)
     (fun z=>bound_add _ _ _ _ (hC z) (hC z))
     (fun z=>bound_add _ _ _ _ (hD z.1) (hD z.2))
     (mark_cross_le_energy p ins hp0 G)
   rw[markedCoupled_add sup p ins (s,s) hp hp0 L u B B hu huL hB hB C C hC hC,
     markedCoupled_add sup p ins (s,s) hp hp0 L u B B hu huL hB hB _ _ (fun z=>hD z.1) (fun z=>hD z.2)] at h1
   rw[marked_marginal_left sup p ins s hp hp0 hIns L u B hu huL hB D hD,
     marked_marginal_right sup p ins s hp hp0 hIns L u B hu huL hB D hD] at h1
   unfold F E
   grind
 have hConv:=finite_marked_poisson_covariance sup p ins s hp hp0 hIns L M hL hM G G hG hG
 exact riemann_upper F L _ E hL hPoint hConv
end R141PoissonMarked
#print axioms R141PoissonMarked.finite_marked_poisson_poincare
