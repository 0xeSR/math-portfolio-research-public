import R141PoissonFinitePoincare
namespace R141PoissonAnalytic
open Lean.Grind R141PoissonSeries R141Determinant SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem poisson_expectation_finite_sum (sup:SupExists (K:=K))(lam M:K)(hlam:0≤lam)(hM:0≤M)
 {m:Nat}(f:Fin m→Nat→K)(hf:∀i k,bounded M (f i k)):
 PoissonExpectation sup lam (fun k=>R141Polar.sumV (fun i=>f i k))=
 R141Polar.sumV (fun i=>PoissonExpectation sup lam (f i)):=by
 induction m with
 |zero=>
   change PoissonExpectation sup lam (fun _=>0)=0
   exact poisson_expectation_const sup lam 0 hlam
 |succ m ih=>
   simp only[R141Polar.sumV]
   have hB:∀k,bounded ((m:K)*M) (R141Polar.sumV (fun i:Fin m=>f i.castSucc k)):=by
     intro k
     classical
     have h:=series_bound (fun j=>if hj:j<m then f (⟨j,hj⟩:Fin m).castSucc k else 0) (fun _=>M) m (by
       intro j hj
       rw[dif_pos hj]
       exact hf (⟨j,hj⟩:Fin m).castSucc k)
     rw[series_constant] at h
     have he:series (fun j=>if hj:j<m then f (⟨j,hj⟩:Fin m).castSucc k else 0) m=R141Polar.sumV (fun i:Fin m=>f i.castSucc k):=by
       unfold series;congr 1;funext i;dsimp only;rw[dif_pos i.isLt]
     rwa[he] at h
   have hMp:0≤(m:K)*M:=OrderedRing.mul_nonneg (nat_nonnegative (K:=K) m) hM
   rw[expectation_add_any sup lam ((m:K)*M) M hlam hMp hM _ _ hB (fun k=>hf (Fin.last m) k)]
   rw[ih (fun i=>f i.castSucc) (fun i=>hf i.castSucc)]
end R141PoissonAnalytic
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem markStep_poisson_comm {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(act:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(lam M:K)(hlam:0≤lam)(hM:0≤M)(f:Nat→S→K)(hf:∀k s,bounded M (f k s)):
 markStep p act (fun s=>PoissonExpectation sup lam (fun k=>f k s))=
 (fun s=>PoissonExpectation sup lam (fun k=>markStep p act (f k) s)):=by
 funext s
 have hSum:∀{n:Nat}(q:Fin n→K),(∀i,0≤q i)→∀i,q i≤R141Polar.sumV q:=by
   intro n
   induction n with
   |zero=>intro q hq i;exact Fin.elim0 i
   |succ n ih=>
     intro q hq i
     simp only[R141Polar.sumV]
     refine Fin.lastCases (motive:=fun i=>q i≤R141Polar.sumV (fun j:Fin n=>q j.castSucc)+q (Fin.last n)) ?_ ?_ i
     · have hh:=R141Packing.sum_le (fun _:Fin n=>(0:K)) (fun j=>q j.castSucc) (fun j=>hq j.castSucc)
       rw[R141Packing.sum_zero] at hh;grind
     · intro j
       have hh:=ih (fun k=>q k.castSucc) (fun k=>hq k.castSucc) j
       have hqL:=hq (Fin.last n);grind
 have hp1:∀i,p i≤1:=by intro i;have h:=hSum p hp0 i; rwa[hp] at h
 have hf':∀i k,bounded M (p i*f k (act s i)):=by
   intro i k
   have h:=bound_product _ _ _ _ (show 0≤(1:K) by grind) hM (show Bound 1 (p i) from ⟨by have h:=hp0 i;grind,hp1 i⟩) (hf k (act s i))
   unfold Bound bounded at *;grind
 unfold markStep
 rw[poisson_expectation_finite_sum sup lam M hlam hM _ hf']
 congr 1;funext i
 exact (poisson_expectation_scale sup lam M (p i) hlam hM _ (fun k=>hf k (act s i))).symm
end R141PoissonMarked
#print axioms R141PoissonMarked.markStep_poisson_comm
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem iterStep_poisson_comm {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(act:S→Fin m→S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(lam M:K)(hlam:0≤lam)(hM:0≤M)(f:Nat→S→K)(hf:∀k s,bounded M (f k s))(n:Nat):
 iterStep (markStep p act) n (fun s=>PoissonExpectation sup lam (fun k=>f k s))=
 (fun s=>PoissonExpectation sup lam (fun k=>iterStep (markStep p act) n (f k) s)):=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   simp only[iterStep]
   rw[ih,markStep_poisson_comm sup p act hp hp0 lam M hlam hM _ (fun k s=>iterStep_bound p act hp hp0 n (f k) M (hf k) s)]
theorem markedSingle_bound {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L M:K)(hL:0≤L)(hM:0≤M)(G:S→K)(hG:∀s,bounded M (G s)):
 bounded M (markedSingle sup p ins s L G):=
 poisson_expectation_bound sup L M hL hM _ (fun k=>iterStep_bound p ins hp hp0 k G M hG s)
theorem markedCoupled_conditional_product {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L u M:K)(_hu:0≤u)(huL:u≤L)(hM:0≤M)
 (H G:S→K)(hH:∀s,bounded M (H s))(hG:∀s,bounded M (G s)):
 markedCoupled sup p ins (s,s) L u (fun z=>H z.1*G z.2)=
 markedSingle sup p ins s u (fun z=>markedSingle sup p ins z (L-u) H*markedSingle sup p ins z (L-u) G):=by
 let a:=L-u
 have ha:0≤a:=by grind
 let A:=markStep p (sharedAction ins)
 let B:=markStep p (leftAction ins)
 let C:=markStep p (rightAction ins)
 let f:=fun z:S×S=>H z.1*G z.2
 let F:=fun j k=>iterStep B j (iterStep C k f)
 let h:=fun z=>markedSingle sup p ins z a H
 let g:=fun z=>markedSingle sup p ins z a G
 have hMM:=OrderedRing.mul_nonneg hM hM
 have hF:∀j k z,bounded (M*M) (F j k z):=fun j k=>iterStep_bound p (leftAction ins) hp hp0 j _ (M*M)
   (iterStep_bound p (rightAction ins) hp hp0 k f (M*M) (fun z=>bound_product _ _ _ _ hM hM (hH z.1) (hG z.2)))
 have hP:∀j k z,F j k z=iterStep (markStep p ins) j H z.1*iterStep (markStep p ins) k G z.2:=by
   intro j k z;unfold F B C f
   rw[right_iter_product,left_iter_product]
 have hGk:∀j z,PoissonExpectation sup a (fun k=>F j k z)=iterStep (markStep p ins) j H z.1*g z.2:=by
   intro j z
   have he:(fun k=>F j k z)=(fun k=>iterStep (markStep p ins) j H z.1*iterStep (markStep p ins) k G z.2):=funext (fun k=>hP j k z)
   rw[he,poisson_expectation_scale sup a M _ ha hM _ (fun k=>iterStep_bound p ins hp hp0 k G M hG z.2)]
   rfl
 let V:=fun j z=>PoissonExpectation sup a (fun k=>F j k z)
 have hV:∀j z,bounded (M*M) (V j z):=fun j z=>poisson_expectation_bound sup a (M*M) ha hMM _ (fun k=>hF j k z)
 have hVj:∀z,PoissonExpectation sup a (fun j=>V j z)=h z.1*g z.2:=by
   intro z
   have he:(fun j=>V j z)=(fun j=>g z.2*iterStep (markStep p ins) j H z.1):=by
     funext j;have hh:=hGk j z;unfold V;grind
   rw[he,poisson_expectation_scale sup a M _ ha hM _ (fun j=>iterStep_bound p ins hp hp0 j H M hH z.1)]
   unfold h markedSingle;grind
 have hOuter:∀i,PoissonExpectation sup a (fun j=>PoissonExpectation sup a (fun k=>iterStep A i (F j k) (s,s)))=
   iterStep (markStep p ins) i (fun z=>h z*g z) s:=by
   intro i
   have he:(fun j=>PoissonExpectation sup a (fun k=>iterStep A i (F j k) (s,s)))=
        (fun j=>iterStep A i (V j) (s,s)):=by
     funext j
     exact (congrFun (iterStep_poisson_comm sup p (sharedAction ins) hp hp0 a (M*M) ha hMM (F j) (hF j) i) (s,s)).symm
   rw[he]
   rw[←show iterStep A i (fun z=>PoissonExpectation sup a (fun j=>V j z)) (s,s)=
        PoissonExpectation sup a (fun j=>iterStep A i (V j) (s,s)) from
       congrFun (iterStep_poisson_comm sup p (sharedAction ins) hp hp0 a (M*M) ha hMM V hV i) (s,s)]
   rw[show (fun z=>PoissonExpectation sup a (fun j=>V j z))=(fun z=>h z.1*g z.2) from funext hVj]
   exact shared_diagonal_iter p ins i h g s
 unfold markedCoupled sharedTripleRange markedSingle
 change PoissonExpectation sup u (fun i=>PoissonExpectation sup a (fun j=>PoissonExpectation sup a (fun k=>iterStep A i (F j k) (s,s))))=
      PoissonExpectation sup u (fun i=>iterStep (markStep p ins) i (fun z=>h z*g z) s)
 congr 1;funext i;exact hOuter i
end R141PoissonMarked
#print axioms R141PoissonMarked.markedCoupled_conditional_product
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def UniformlyBounded {S:Type}(f:S→K):Prop:=∃M:K,0≤M∧∀s,bounded M (f s)
theorem ub_const {S:Type}(a:K):UniformlyBounded (fun _:S=>a):=⟨mag a,mag_nonneg _,fun _=>mag_bound _⟩
theorem ub_add {S:Type}(f g:S→K)(hf:UniformlyBounded f)(hg:UniformlyBounded g):UniformlyBounded (fun s=>f s+g s):=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 exact ⟨A+B,by grind,fun s=>bound_add _ _ _ _ (hf s) (hg s)⟩
theorem ub_scale {S:Type}(c:K)(f:S→K)(hf:UniformlyBounded f):UniformlyBounded (fun s=>c*f s):=by
 obtain ⟨A,hA,hf⟩:=hf
 exact ⟨mag c*A,OrderedRing.mul_nonneg (mag_nonneg _) hA,fun s=>bound_product _ _ _ _ (mag_nonneg _) hA (mag_bound _) (hf s)⟩
theorem ub_mul {S:Type}(f g:S→K)(hf:UniformlyBounded f)(hg:UniformlyBounded g):UniformlyBounded (fun s=>f s*g s):=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 exact ⟨A*B,OrderedRing.mul_nonneg hA hB,fun s=>bound_product _ _ _ _ hA hB (hf s) (hg s)⟩
def boundedDomain (S:Type):Domain S K:=⟨UniformlyBounded,ub_const,ub_add,ub_scale,ub_mul⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem iterStep_scale {S:Type}{m:Nat}(p:Fin m→K)(act:S→Fin m→S)(n:Nat)(f:S→K)(c:K):
 iterStep (markStep p act) n (fun s=>c*f s)=(fun s=>c*iterStep (markStep p act) n f s):=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only[iterStep];rw[ih,markStep_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem iterStep_add {S:Type}{m:Nat}(p:Fin m→K)(act:S→Fin m→S)(n:Nat)(f g:S→K):
 iterStep (markStep p act) n (fun s=>f s+g s)=(fun s=>iterStep (markStep p act) n f s+iterStep (markStep p act) n g s):=by
 have he:(fun s=>f s+g s-g s)=f:=by funext s;grind
 have h:=iterStep_sub p act n (fun s=>f s+g s) g
 rw[he] at h
 funext s
 have hh:=congrFun h s
 grind
theorem markedSingle_mono {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L)(f g:S→K)(hf:UniformlyBounded f)(hg:UniformlyBounded g)
 (hfg:∀s,f s≤g s):markedSingle sup p ins s L f≤markedSingle sup p ins s L g:=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 unfold markedSingle
 apply poisson_expectation_mono sup L (A+B) hL (by grind)
 · intro k;exact bound_relax _ _ _ (iterStep_bound p ins hp hp0 k f A hf s) (by grind)
 · intro k;exact bound_relax _ _ _ (iterStep_bound p ins hp hp0 k g B hg s) (by grind)
 · exact fun k=>iterStep_mono p ins hp0 k f g hfg s
theorem markedSingle_const {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(L:K)(hL:0≤L)(c:K):
 markedSingle sup p ins s L (fun _=>c)=c:=by
 have h:∀n,iterStep (markStep p ins) n (fun _=>c)=(fun _=>c):=by
   intro n;induction n with
   |zero=>rfl
   |succ n ih=>simp only[iterStep,ih];exact markStep_const p ins hp c
 unfold markedSingle
 have he:(fun n=>iterStep (markStep p ins) n (fun _=>c) s)=(fun _=>c):=by funext n;rw[h n]
 rw[he];exact poisson_expectation_const sup L c hL
theorem markedSingle_add {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L)(f g:S→K)(hf:UniformlyBounded f)(hg:UniformlyBounded g):
 markedSingle sup p ins s L (fun z=>f z+g z)=markedSingle sup p ins s L f+markedSingle sup p ins s L g:=by
 obtain ⟨A,hA,hf⟩:=hf;obtain ⟨B,hB,hg⟩:=hg
 unfold markedSingle
 have h:(fun n=>iterStep (markStep p ins) n (fun z=>f z+g z) s)=(fun n=>iterStep (markStep p ins) n f s+iterStep (markStep p ins) n g s):=by
   funext n;rw[iterStep_add]
 rw[h,expectation_add_any sup L A B hL hA hB _ _ (fun n=>iterStep_bound p ins hp hp0 n f A hf s) (fun n=>iterStep_bound p ins hp hp0 n g B hg s)]
theorem markedSingle_scale {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L)(c:K)(f:S→K)(hf:UniformlyBounded f):
 markedSingle sup p ins s L (fun z=>c*f z)=c*markedSingle sup p ins s L f:=by
 obtain ⟨A,hA,hf⟩:=hf
 unfold markedSingle
 have h:(fun n=>iterStep (markStep p ins) n (fun z=>c*f z) s)=(fun n=>c*iterStep (markStep p ins) n f s):=by
   funext n;rw[iterStep_scale]
 rw[h,poisson_expectation_scale sup L A c hL hA _ (fun n=>iterStep_bound p ins hp hp0 n f A hf s)]
noncomputable def markedExpectation {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L:K)(hL:0≤L):Expectation S K where
 toDomain:=boundedDomain S
 E:=markedSingle sup p ins s L
 linear_add:=markedSingle_add sup p ins s hp hp0 L hL
 linear_scale:=markedSingle_scale sup p ins s hp hp0 L hL
 monotone:=markedSingle_mono sup p ins s hp hp0 L hL
 norm:=markedSingle_const sup p ins s hp L hL 1
end R141PoissonMarked
#print axioms R141PoissonMarked.markedExpectation
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem markedCoupled_scale {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L u M c:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)
 (f:S×S→K)(hf:∀z,bounded M (f z)):
 markedCoupled sup p ins s L u (fun z=>c*f z)=c*markedCoupled sup p ins s L u f:=by
 let F:=markCoefficients p ins s f
 have hF:∀i j k,bounded M (F i j k):=mark_coefficients_bound p ins s hp hp0 f M hf
 have hSc:markCoefficients p ins s (fun z=>c*f z)=(fun i j k=>c*F i j k):=by
   funext i j k
   unfold markCoefficients F
   rw[iterStep_scale p (rightAction ins) k f c]
   rw[iterStep_scale p (leftAction ins) j (iterStep (markStep p (rightAction ins)) k f) c]
   rw[iterStep_scale p (sharedAction ins) i (iterStep (markStep p (leftAction ins)) j (iterStep (markStep p (rightAction ins)) k f)) c]
   rfl
 have ha:0≤L-u:=by grind
 unfold markedCoupled sharedTripleRange
 rw[hSc]
 have he:∀i j,PoissonExpectation sup (L-u) (fun k=>c*F i j k)=c*PoissonExpectation sup (L-u) (F i j):=fun i j=>
   poisson_expectation_scale sup (L-u) M c ha hM _ (hF i j)
 have he2:∀i,PoissonExpectation sup (L-u) (fun j=>PoissonExpectation sup (L-u) (fun k=>c*F i j k))=
      c*PoissonExpectation sup (L-u) (fun j=>PoissonExpectation sup (L-u) (F i j)):=by
   intro i
   rw[show (fun j=>PoissonExpectation sup (L-u) (fun k=>c*F i j k))=(fun j=>c*PoissonExpectation sup (L-u) (F i j)) from funext (he i)]
   exact poisson_expectation_scale sup _ M c ha hM _ (fun j=>poisson_expectation_bound sup _ M ha hM _ (hF i j))
 rw[show (fun i=>PoissonExpectation sup (L-u) (fun j=>PoissonExpectation sup (L-u) (fun k=>c*F i j k)))=(fun i=>c*PoissonExpectation sup (L-u) (fun j=>PoissonExpectation sup (L-u) (F i j))) from funext he2]
 exact poisson_expectation_scale sup u M c hu hM _ (fun i=>poisson_expectation_bound sup _ M ha hM _ (fun j=>poisson_expectation_bound sup _ M ha hM _ (hF i j)))
theorem markedCoupled_const {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(L u c:K)(hu:0≤u)(huL:u≤L):
 markedCoupled sup p ins s L u (fun _=>c)=c:=by
 have hc:∀(a:S×S→Fin m→S×S)(n:Nat),iterStep (markStep p a) n (fun _=>c)=(fun _=>c):=by
   intro a n;induction n with
   |zero=>rfl
   |succ n ih=>simp only[iterStep,ih];exact markStep_const p a hp c
 have he:markCoefficients p ins s (fun _=>c)=(fun _ _ _=>c):=by
   funext i j k
   unfold markCoefficients;rw[hc,hc,hc]
 unfold markedCoupled sharedTripleRange
 rw[he]
 have h1:PoissonExpectation sup (L-u) (fun _=>c)=c:=poisson_expectation_const sup _ c (by grind)
 rw[show (fun i:Nat=>PoissonExpectation sup (L-u) (fun j:Nat=>PoissonExpectation sup (L-u) (fun k:Nat=>c)))=(fun _=>c) from by funext i;rw[show (fun j:Nat=>PoissonExpectation sup (L-u) (fun k:Nat=>c))=(fun _=>c) from funext (fun _=>h1)];exact h1]
 exact poisson_expectation_const sup u c hu
noncomputable def coupledExpectation {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S×S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(L u:K)(hu:0≤u)(huL:u≤L):Expectation (S×S) K where
 toDomain:=boundedDomain _
 E:=markedCoupled sup p ins s L u
 linear_add:=by
   intro f g hf hg
   obtain ⟨M,hM,hf⟩:=hf
   obtain ⟨N,hN,hg⟩:=hg
   exact markedCoupled_add sup p ins s hp hp0 L u M N hu huL hM hN f g hf hg
 linear_scale:=by
   intro c f hf
   obtain ⟨M,hM,hf⟩:=hf
   exact markedCoupled_scale sup p ins s hp hp0 L u M c hu huL hM f hf
 monotone:=by
   intro f g hf hg hfg
   obtain ⟨M,hM,hf⟩:=hf
   obtain ⟨N,hN,hg⟩:=hg
   exact markedCoupled_mono sup p ins s hp hp0 L u (M+N) hu huL (by grind) f g
     (fun s=>bound_relax _ _ _ (hf s) (by grind)) (fun s=>bound_relax _ _ _ (hg s) (by grind)) hfg
 norm:=markedCoupled_const sup p ins s hp L u 1 hu huL
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem expectation_finite_sum {S:Type}(P:Expectation S K){n:Nat}(f:Fin n→S→K)(hf:∀i,P.valid (f i)):
 P.E (fun s=>R141Polar.sumV (fun i=>f i s))=R141Polar.sumV (fun i=>P.E (f i)):=by
 induction n with
 |zero=>exact E_const P 0
 |succ n ih=>
   simp only[R141Polar.sumV]
   rw[P.linear_add _ _ (finite_sum_valid P.toDomain _ (fun i=>hf i.castSucc)) (hf _),ih]
   exact fun i=>hf i.castSucc
theorem conditional_square_lower {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)(H:S→K)(hH:∀s,bounded M (H s)):
 markedSingle sup p ins s L H*markedSingle sup p ins s L H≤
 markedCoupled sup p ins (s,s) L u (fun z=>H z.1*H z.2):=by
 let h:=fun z=>markedSingle sup p ins z (L-u) H
 have hB:∀z,bounded M (h z):=fun z=>markedSingle_bound sup p ins z hp hp0 (L-u) M (by grind) hM H hH
 let P:=markedExpectation sup p ins s hp hp0 u hu
 have hv:P.valid h:=⟨M,hM,hB⟩
 have hSquare:=square_mean_lower P h hv
 have hC:=markedCoupled_conditional_product sup p ins s hp hp0 L u M hu huL hM H H hH hH
 have hMrg:=marked_marginal_left sup p ins s hp hp0 hIns L u M hu huL hM H hH
 have hCond:=markedCoupled_conditional_product sup p ins s hp hp0 L u (M+1) hu huL (by grind) H (fun _=>1)
    (fun z=>bound_relax _ _ _ (hH z) (by grind)) (fun _=>by unfold bounded;grind)
 have he:(fun z:S×S=>H z.1*(1:K))=(fun z=>H z.1):=by funext z;grind
 rw[he,hMrg] at hCond
 have hEq:(fun z:S=>markedSingle sup p ins z (L-u) H*markedSingle sup p ins z (L-u) (fun _=>1))=h:=by
   funext z;rw[markedSingle_const sup p ins z hp (L-u) (by grind) 1]
   unfold h;grind
 rw[hEq] at hCond
 change markedSingle sup p ins s u h*markedSingle sup p ins s u h≤markedSingle sup p ins s u (fun z=>h z*h z) at hSquare
 rw[←hCond] at hSquare
 rwa[←hC] at hSquare
end R141PoissonMarked
#print axioms R141PoissonMarked.coupledExpectation
#print axioms R141PoissonMarked.conditional_square_lower
namespace R141PoissonMarked
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Gram SmartSupConvolution SmartMatrixLimit SmartRealCompactness R141Admissible R141L2 R141PoissonCovariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def addOne {S:Type}{m:Nat}(ins:S→Fin m→S)(G:S→K)(i:Fin m)(z:S):K:=G (ins z i)-G z
noncomputable def firstChaos {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)(L:K)(G:S→K):K:=
 R141Polar.sumV (fun i=>p i*(markedSingle sup p ins s L (addOne ins G i)*markedSingle sup p ins s L (addOne ins G i)))
theorem marked_cross_lower {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L u M:K)(hu:0≤u)(huL:u≤L)(hM:0≤M)(G:S→K)(hG:∀s,bounded M (G s)):
 firstChaos sup p ins s L G≤markedCoupled sup p ins (s,s) L u (markCross p ins G):=by
 let P:=coupledExpectation sup p ins (s,s) hp hp0 L u hu huL
 let D:=addOne ins G
 have hD:∀i z,bounded (2*M) (D i z):=by
   intro i z
   have h:=bound_sub _ _ _ _ (hG (ins z i)) (hG z)
   unfold D addOne Bound bounded at *;grind
 let f:=fun i (z:S×S)=>D i z.1*D i z.2
 have hf:∀i,P.valid (f i):=by
   intro i
   refine ⟨(2*M)*(2*M),OrderedRing.mul_nonneg (by grind) (by grind),?_⟩
   intro z;exact bound_product _ _ _ _ (by grind) (by grind) (hD i z.1) (hD i z.2)
 have hF:∀i,P.valid (fun z=>p i*f i z):=fun i=>P.scale _ _ (hf i)
 have h:=expectation_finite_sum P (fun i z=>p i*f i z) hF
 have he:(fun i=>P.E (fun z=>p i*f i z))=(fun i=>p i*P.E (f i)):=funext (fun i=>P.linear_scale _ _ (hf i))
 rw[he] at h
 change markedCoupled sup p ins (s,s) L u (markCross p ins G)=R141Polar.sumV (fun i=>p i*markedCoupled sup p ins (s,s) L u (f i)) at h
 rw[h]
 unfold firstChaos
 apply R141Packing.sum_le
 intro i
 exact OrderedRing.mul_le_mul_of_nonneg_left
   (conditional_square_lower sup p ins s hp hp0 hIns L u (2*M) hu huL (by grind) (D i) (hD i)) (hp0 i)
theorem riemann_lower (F:K→K)(L A B:K)(hL:0≤L)(hBound:∀x,0≤x→x≤L→B≤F x)
 (hConv:Conv (leftSums F L) A):L*B≤A:=by
 have he:(fun n=>leftSums (fun x=> -F x) L n)=(fun n=> -leftSums F L n):=by
   funext n
   unfold leftSums
   let h:=L/((n+1:Nat):K)
   have hh:(fun j:Nat=>h * -F ((j:K)*h))=(fun j:Nat=>(-1)*(h*F ((j:K)*h))):=by funext j;grind
   change series (fun j=>h * -F ((j:K)*h)) (n+1)= -series (fun j=>h*F ((j:K)*h)) (n+1)
   rw[hh,series_scale];grind
 have hC:Conv (leftSums (fun x=> -F x) L) (-A):=by
   have h:=conv_neg _ _ hConv
   rw[←he] at h;exact h
 have h:=riemann_upper (fun x=> -F x) L (-A) (-B) hL (fun x hx hxL=>by have h:=hBound x hx hxL;grind) hC
 grind
theorem finite_marked_poisson_variance_lower {S:Type}{m:Nat}(sup:SupExists (K:=K))(p:Fin m→K)(ins:S→Fin m→S)(s:S)
 (hp:R141Polar.sumV p=1)(hp0:∀i,0≤p i)(hIns:∀s i j,ins (ins s i) j=ins (ins s j) i)
 (L M:K)(hL:0≤L)(hM:0≤M)(G:S→K)(hG:∀s,bounded M (G s)):
 L*firstChaos sup p ins s L G≤markedSingle sup p ins s L (fun z=>G z*G z)-(markedSingle sup p ins s L G)*(markedSingle sup p ins s L G):=by
 have hConv:=finite_marked_poisson_covariance sup p ins s hp hp0 hIns L M hL hM G G hG hG
 exact riemann_lower (fun u=>markedCoupled sup p ins (s,s) L u (markCross p ins G)) L _ _ hL
    (fun u hu huL=>marked_cross_lower sup p ins s hp hp0 hIns L u M hu huL hM G hG) hConv
end R141PoissonMarked
#print axioms R141PoissonMarked.finite_marked_poisson_variance_lower
