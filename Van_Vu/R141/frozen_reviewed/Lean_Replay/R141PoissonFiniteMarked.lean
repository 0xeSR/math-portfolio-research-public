import R141PoissonCovarianceIntegral
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def markStep {S:Type}{m:Nat}(p:Fin m→K)(act:S→Fin m→S)(f:S→K)(s:S):K:=
 R141Polar.sumV (fun i=>p i*f (act s i))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem markStep_sub {S:Type}{m:Nat}(p:Fin m→K)(act:S→Fin m→S)(f g:S→K):
 markStep p act (fun s=>f s-g s)=(fun s=>markStep p act f s-markStep p act g s):=by
 funext s
 unfold markStep
 have he:(fun i=>p i*(f (act s i)-g (act s i)))=(fun i=>p i*f (act s i)+(-1)*(p i*g (act s i))):=by funext i;grind
 rw[he,R141Polar.sumV_add,R141Polar.sumV_scale];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem markStep_scale {S:Type}{m:Nat}(p:Fin m→K)(act:S→Fin m→S)(f:S→K)(c:K):
 markStep p act (fun s=>c*f s)=(fun s=>c*markStep p act f s):=by
 funext s;unfold markStep
 have he:(fun i=>p i*(c*f (act s i)))=(fun i=>c*(p i*f (act s i))):=by funext i;grind
 rw[he,R141Polar.sumV_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem markStep_const {S:Type}{m:Nat}(p:Fin m→K)(act:S→Fin m→S)(hp:R141Polar.sumV p=1)(c:K):
 markStep p act (fun _=>c)=(fun _=>c):=by
 funext s;unfold markStep
 have he:(fun i=>p i*c)=(fun i=>c*p i):=by funext i;grind
 rw[he,R141Polar.sumV_scale,hp];grind
theorem markStep_bound {S:Type}{m:Nat}(p:Fin m→K)(act:S→Fin m→S)(hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)
 (f:S→K)(M:K)(hf:∀s,bounded M (f s)):∀s,bounded M (markStep p act f s):=by
 intro s
 have hlo:=R141Packing.sum_le (fun i=>p i*(-M)) (fun i=>p i*f (act s i)) (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hf (act s i)).1 (hp0 i))
 have hhi:=R141Packing.sum_le (fun i=>p i*f (act s i)) (fun i=>p i*M) (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hf (act s i)).2 (hp0 i))
 have he:(fun i=>p i*(-M))=(fun i=>(-M)*p i):=by funext i;grind
 have he':(fun i=>p i*M)=(fun i=>M*p i):=by funext i;grind
 rw[he,R141Polar.sumV_scale,hp] at hlo
 rw[he',R141Polar.sumV_scale,hp] at hhi
 unfold markStep bounded;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem markStep_comm {S:Type}{m:Nat}(p:Fin m→K)(a b:S→Fin m→S)
 (hab:∀s i j,b (a s i) j=a (b s j) i)(f:S→K):
 markStep p a (markStep p b f)=markStep p b (markStep p a f):=by
 funext s;unfold markStep
 have h1:(fun i=>p i*R141Polar.sumV (fun j=>p j*f (b (a s i) j)))=
       (fun i=>R141Polar.sumV (fun j=>p i*(p j*f (b (a s i) j)))):=by
   funext i;rw[R141Polar.sumV_scale]
 have h2:(fun j=>p j*R141Polar.sumV (fun i=>p i*f (a (b s j) i)))=
       (fun j=>R141Polar.sumV (fun i=>p j*(p i*f (a (b s j) i)))):=by
   funext i;rw[R141Polar.sumV_scale]
 rw[h1,h2,R141Gram.sum_comm]
 congr 1;funext j;congr 1;funext i
 rw[hab s i j];grind
def iterStep {S:Type}(A:(S→K)→S→K):Nat→(S→K)→S→K
 |0,f=>f
 |n+1,f=>A (iterStep A n f)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem iterStep_comm {S:Type}(A B:(S→K)→S→K)(hAB:∀f,A (B f)=B (A f))(n:Nat)(f:S→K):
 A (iterStep B n f)=iterStep B n (A f):=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only[iterStep];rw[hAB,ih]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem iterStep_sub {S:Type}{m:Nat}(p:Fin m→K)(a:S→Fin m→S)(n:Nat)(f g:S→K):
 iterStep (markStep p a) n (fun s=>f s-g s)=(fun s=>iterStep (markStep p a) n f s-iterStep (markStep p a) n g s):=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only[iterStep];rw[ih,markStep_sub]
theorem iterStep_bound {S:Type}{m:Nat}(p:Fin m→K)(a:S→Fin m→S)(hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)
 (n:Nat)(f:S→K)(M:K)(hf:∀s,bounded M (f s)):
 ∀s,bounded M (iterStep (markStep p a) n f s):=by
 induction n with
 |zero=>exact hf
 |succ n ih=>exact markStep_bound p a hp hp0 _ M ih
end R141PoissonMarked
#print axioms R141PoissonMarked.markStep_comm
#print axioms R141PoissonMarked.iterStep_bound
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def sharedAction {S:Type}{m:Nat}(ins:S→Fin m→S)(s:S×S)(i:Fin m):S×S:=(ins s.1 i,ins s.2 i)
def leftAction {S:Type}{m:Nat}(ins:S→Fin m→S)(s:S×S)(i:Fin m):S×S:=(ins s.1 i,s.2)
def rightAction {S:Type}{m:Nat}(ins:S→Fin m→S)(s:S×S)(i:Fin m):S×S:=(s.1,ins s.2 i)
def markCoefficients {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)(f:S×S→K)(i j k:Nat):K:=
 iterStep (markStep p (sharedAction ins)) i (iterStep (markStep p (leftAction ins)) j
   (iterStep (markStep p (rightAction ins)) k f)) s
theorem mark_coefficients_bound {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)(hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)
 (f:S×S→K)(M:K)(hf:∀s,bounded M (f s)):
 ∀i j k,bounded M (markCoefficients p ins s f i j k):=by
 intro i j k
 exact iterStep_bound p (sharedAction ins) hp hp0 i _ M
  (iterStep_bound p (leftAction ins) hp hp0 j _ M (iterStep_bound p (rightAction ins) hp hp0 k f M hf)) s
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mark_coefficients_sub {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)(f g:S×S→K)(i j k:Nat):
 markCoefficients p ins s (fun z=>f z-g z) i j k=markCoefficients p ins s f i j k-markCoefficients p ins s g i j k:=by
 unfold markCoefficients
 rw[iterStep_sub,iterStep_sub,iterStep_sub]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem mark_coefficients_shifts {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)(f:S×S→K)(i j k:Nat):
 markCoefficients p ins s f (i+1) j k=markCoefficients p ins s (markStep p (sharedAction ins) f) i j k∧
 markCoefficients p ins s f i (j+1) k=markCoefficients p ins s (markStep p (leftAction ins) f) i j k∧
 markCoefficients p ins s f i j (k+1)=markCoefficients p ins s (markStep p (rightAction ins) f) i j k:=by
 let A:=markStep p (sharedAction ins)
 let B:=markStep p (leftAction ins)
 let C:=markStep p (rightAction ins)
 have hAB:∀g,A (B g)=B (A g):=by
   intro g;apply markStep_comm
   intro z a b;unfold sharedAction leftAction
   congr 1;exact hIns z.1 a b
 have hAC:∀g,A (C g)=C (A g):=by
   intro g;apply markStep_comm
   intro z a b;unfold sharedAction rightAction
   congr 1;exact hIns z.2 a b
 have hBC:∀g,B (C g)=C (B g):=by
   intro g;apply markStep_comm;intro z a b;rfl
 constructor
 · change A (iterStep A i (iterStep B j (iterStep C k f))) s=iterStep A i (iterStep B j (iterStep C k (A f))) s
   rw[iterStep_comm A A (fun _=>rfl),iterStep_comm A B hAB,iterStep_comm A C hAC]
 constructor
 · change iterStep A i (B (iterStep B j (iterStep C k f))) s=iterStep A i (iterStep B j (iterStep C k (B f))) s
   rw[iterStep_comm B B (fun _=>rfl),iterStep_comm B C hBC]
 · change iterStep A i (iterStep B j (C (iterStep C k f))) s=iterStep A i (iterStep B j (iterStep C k (C f))) s
   rw[iterStep_comm C C (fun _=>rfl)]
def markDiff {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(f:S×S→K)(s:S×S):K:=
 (markStep p (sharedAction ins) f s-f s)-(markStep p (leftAction ins) f s-f s)-
   (markStep p (rightAction ins) f s-f s)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem marked_shared_diff {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)(f:S×S→K):
 sharedDiffRange (markCoefficients p ins s f)=markCoefficients p ins s (markDiff p ins f):=by
 funext i j k
 unfold sharedDiffRange markDiff
 rw[mark_coefficients_sub,mark_coefficients_sub,mark_coefficients_sub,mark_coefficients_sub,mark_coefficients_sub]
 have h:=mark_coefficients_shifts p ins s hIns f i j k
 rw[h.1,h.2.1,h.2.2]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem marked_product_cancellation {S:Type}{m:Nat}(p:Fin m→K)(hp:R141Polar.sumV p=1)(ins:S→Fin m→S)(H G:S→K):
 markDiff p ins (fun s=>H s.1*G s.2)=
  (fun s=>R141Polar.sumV (fun i=>p i*((H (ins s.1 i)-H s.1)*(G (ins s.2 i)-G s.2)))):=by
 funext s
 let f:=fun z:S×S=>H z.1*G z.2
 have he:(fun i=>p i*f s)=(fun i=>f s*p i):=by funext i;grind
 have hConst:R141Polar.sumV (fun i=>p i*f s)=f s:=by rw[he,R141Polar.sumV_scale,hp];grind
 have hpoint:(fun i=>p i*((H (ins s.1 i)-H s.1)*(G (ins s.2 i)-G s.2)))=
   (fun i=>((p i*f (sharedAction ins s i)-p i*f s)-(p i*f (leftAction ins s i)-p i*f s))-
          (p i*f (rightAction ins s i)-p i*f s)):=by
   funext i;unfold f sharedAction leftAction rightAction;grind
 rw[hpoint]
 have hsub:∀(a b:Fin m→K),R141Polar.sumV (fun i=>a i-b i)=R141Polar.sumV a-R141Polar.sumV b:=by
   intro a b
   have h:(fun i=>a i-b i)=(fun i=>a i+(-1)*b i):=by funext i;grind
   rw[h,R141Polar.sumV_add,R141Polar.sumV_scale];grind
 rw[hsub,hsub,hsub,hsub,hsub,hConst]
 rfl
noncomputable def markedCoupled {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)(L u:K)(f:S×S→K):K:=
 sharedTripleRange sup L u (markCoefficients p ins s f)
theorem marked_poisson_integral {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L M:K)(hL:0≤L)(hM:0≤M)(H G:S→K)(hH:∀s,bounded M (H s))(hG:∀s,bounded M (G s)):
 Conv (leftSums (fun u=>markedCoupled sup p ins s L u
    (fun z=>R141Polar.sumV (fun i=>p i*((H (ins z.1 i)-H z.1)*(G (ins z.2 i)-G z.2))))) L)
   (markedCoupled sup p ins s L L (fun z=>H z.1*G z.2)-markedCoupled sup p ins s L 0 (fun z=>H z.1*G z.2)):=by
 let f:=fun z:S×S=>H z.1*G z.2
 have hF:∀z,bounded (M*M) (f z):=fun z=>bound_product _ _ _ _ hM hM (hH z.1) (hG z.2)
 have h:=shared_triple_integral sup L (M*M) hL (OrderedRing.mul_nonneg hM hM) (markCoefficients p ins s f)
   (mark_coefficients_bound p ins s hp hp0 f (M*M) hF)
 rw[marked_shared_diff p ins s hIns f,marked_product_cancellation p hp ins H G] at h
 exact h
end R141PoissonMarked
#print axioms R141PoissonMarked.marked_poisson_integral
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable def markedSingle {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)(L:K)(H:S→K):K:=
 PoissonExpectation sup L (fun i=>iterStep (markStep p ins) i H s)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shared_diagonal_iter {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(n:Nat)(H G:S→K)(s:S):
 iterStep (markStep p (sharedAction ins)) n (fun z=>H z.1*G z.2) (s,s)=
   iterStep (markStep p ins) n (fun z=>H z*G z) s:=by
 induction n generalizing s with
 |zero=>rfl
 |succ n ih=>
   simp only[iterStep,markStep,sharedAction]
   congr 1;funext i;rw[ih]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem right_iter_product {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(n:Nat)(H G:S→K):
 iterStep (markStep p (rightAction ins)) n (fun z=>H z.1*G z.2)=
  (fun z=>H z.1*iterStep (markStep p ins) n G z.2):=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   simp only[iterStep]
   rw[ih];funext z;unfold markStep rightAction
   have h:(fun i=>p i*(H z.1*iterStep (markStep p ins) n G (ins z.2 i)))=
      (fun i=>H z.1*(p i*iterStep (markStep p ins) n G (ins z.2 i))):=by funext i;grind
   change R141Polar.sumV (fun i=>p i*(H z.1*iterStep (markStep p ins) n G (ins z.2 i)))=H z.1*R141Polar.sumV (fun i=>p i*iterStep (markStep p ins) n G (ins z.2 i))
   rw[h,R141Polar.sumV_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem left_iter_product {S:Type}{m:Nat}(p:Fin m→K)(ins:S→Fin m→S)(n:Nat)(H G:S→K):
 iterStep (markStep p (leftAction ins)) n (fun z=>H z.1*G z.2)=
  (fun z=>iterStep (markStep p ins) n H z.1*G z.2):=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   simp only[iterStep]
   rw[ih];funext z;unfold markStep leftAction
   have h:(fun i=>p i*(iterStep (markStep p ins) n H (ins z.1 i)*G z.2))=
      (fun i=>G z.2*(p i*iterStep (markStep p ins) n H (ins z.1 i))):=by funext i;grind
   change R141Polar.sumV (fun i=>p i*(iterStep (markStep p ins) n H (ins z.1 i)*G z.2))=R141Polar.sumV (fun i=>p i*iterStep (markStep p ins) n H (ins z.1 i))*G z.2
   rw[h,R141Polar.sumV_scale];grind
theorem marked_endpoints {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L M:K)(hL:0≤L)(hM:0≤M)
 (H G:S→K)(hH:∀s,bounded M (H s))(hG:∀s,bounded M (G s)):
 markedCoupled sup p ins (s,s) L L (fun z=>H z.1*G z.2)=markedSingle sup p ins s L (fun z=>H z*G z)∧
 markedCoupled sup p ins (s,s) L 0 (fun z=>H z.1*G z.2)=markedSingle sup p ins s L H*markedSingle sup p ins s L G:=by
 let f:=fun z:S×S=>H z.1*G z.2
 let a:=markCoefficients p ins (s,s) f
 have hMM:=OrderedRing.mul_nonneg hM hM
 have hA:∀i j k,bounded (M*M) (a i j k):=mark_coefficients_bound p ins (s,s) hp hp0 f (M*M)
   (fun z=>bound_product _ _ _ _ hM hM (hH z.1) (hG z.2))
 unfold markedCoupled sharedTripleRange
 change PoissonExpectation sup L (fun i=>PoissonExpectation sup (L-L) (fun j=>PoissonExpectation sup (L-L) (a i j)))=_
  ∧PoissonExpectation sup 0 (fun i=>PoissonExpectation sup (L-0) (fun j=>PoissonExpectation sup (L-0) (a i j)))=_
 constructor
 · rw[show L-L=0 by grind]
   have he:(fun i=>PoissonExpectation sup 0 (fun j=>PoissonExpectation sup 0 (a i j)))=(fun i=>a i 0 0):=by
      funext i
      have he:(fun j=>PoissonExpectation sup 0 (a i j))=(fun j=>a i j 0):=funext (fun j=>poisson_expectation_zero sup (M*M) hMM _ (hA i j))
      rw[he,poisson_expectation_zero sup (M*M) hMM _ (fun j=>hA i j 0)]
   rw[he]
   unfold markedSingle
   congr 1;funext i
   exact shared_diagonal_iter p ins i H G s
 · rw[show L-0=L by grind]
   rw[poisson_expectation_zero sup (M*M) hMM _ (fun i=>poisson_expectation_bound sup L (M*M) hL hMM _ (fun j=>
      poisson_expectation_bound sup L (M*M) hL hMM _ (hA i j)))]
   have hAE:∀j k,a 0 j k=iterStep (markStep p ins) j H s*iterStep (markStep p ins) k G s:=by
     intro j k
     unfold a markCoefficients f
     simp only[iterStep]
     rw[right_iter_product,left_iter_product]
   have hE:(fun j=>PoissonExpectation sup L (a 0 j))=
     (fun j=>iterStep (markStep p ins) j H s*PoissonExpectation sup L (fun k=>iterStep (markStep p ins) k G s)):=by
     funext j
     have he:a 0 j=(fun k=>iterStep (markStep p ins) j H s*iterStep (markStep p ins) k G s):=funext (hAE j)
     rw[he,poisson_expectation_scale sup L M _ hL hM _ (fun k=>iterStep_bound p ins hp hp0 k G M hG s)]
   rw[hE]
   have hE2:(fun j=>iterStep (markStep p ins) j H s*PoissonExpectation sup L (fun k=>iterStep (markStep p ins) k G s))=
    (fun j=>PoissonExpectation sup L (fun k=>iterStep (markStep p ins) k G s)*iterStep (markStep p ins) j H s):=by funext j;grind
   rw[hE2,poisson_expectation_scale sup L M _ hL hM _ (fun j=>iterStep_bound p ins hp hp0 j H M hH s)]
   unfold markedSingle
   grind
theorem finite_marked_poisson_covariance {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L M:K)(hL:0≤L)(hM:0≤M)(H G:S→K)(hH:∀s,bounded M (H s))(hG:∀s,bounded M (G s)):
 Conv (leftSums (fun u=>markedCoupled sup p ins (s,s) L u
    (fun z=>R141Polar.sumV (fun i=>p i*((H (ins z.1 i)-H z.1)*(G (ins z.2 i)-G z.2))))) L)
   (markedSingle sup p ins s L (fun z=>H z*G z)-markedSingle sup p ins s L H*markedSingle sup p ins s L G):=by
 have h:=marked_poisson_integral sup p ins (s,s) hp hp0 hIns L M hL hM H G hH hG
 have he:=marked_endpoints sup p ins s hp hp0 L M hL hM H G hH hG
 rwa[he.1,he.2] at h
end R141PoissonMarked
#print axioms R141PoissonMarked.finite_marked_poisson_covariance
