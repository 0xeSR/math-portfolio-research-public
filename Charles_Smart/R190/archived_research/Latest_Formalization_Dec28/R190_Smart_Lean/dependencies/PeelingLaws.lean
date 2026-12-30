import PeelingProfiles
namespace PeelingLaws
open Lean.Grind PeelingResidual PeelingScaling PeelingProfiles PeelingTaylor
variable {K X F C Law:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def Coord (D:ResidualData K X F C)(f:F)(mode:Bool)(m:Nat)(b:K)(x:X)(P:K→Prop):K:=
 D.Pr f m mode (fun u=>P (b*(u x-D.H f x)))
structure WeakLawData (K Law:Type)[Field K][LE K][LT K] where
 weak:(Nat→((K→Prop)→K))→Law→Prop
 dirac:K→Law
 diracInj:∀x y,dirac x=dirac y→x=y
 subseq:∀P l (i:Nat→Nat),(∀n,n≤i n)→weak P l→weak (fun n=>P (i n)) l
 unique:∀P l l',weak P l→weak P l'→l=l'
 tight:∀P l,weak P l→∃M:K,0≤M∧Ev (fun n=>3/4<P n (fun z=>AbsLE z M))
 probToWeak:∀P c,(∀e δ:K,0<e→0<δ→Ev (fun n=>1-δ<P n (fun z=>AbsLE (z-c) e)))→weak P (dirac c)
 scalarCompact:∀s:Nat→K,(∃M:K,0≤M∧Ev (fun n=>AbsLE (s n) M))→
   ∃i:Nat→Nat,∃c:K,(∀n,n≤i n)∧Lim (fun n=>s (i n)) c
def PositiveWitness (D:ResidualData K X F C):Prop:=
 ∀f m b P,0<D.Pr f m b P→∃u,P u
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pr_intersect (D:ResidualData K X F C)(f:F)(m:Nat)(b:Bool)(P Q:(X→K)→Prop):
 D.Pr f m b P+D.Pr f m b Q-1≤D.Pr f m b (fun u=>P u∧Q u):=by
 rw[←D.marginal2 f f m b P,←D.marginal2 f f m b Q,←D.marginal2 f f m b (fun u=>P u∧Q u)]
 exact D.intersect f f m b _ _
theorem increasing_ge (m:Nat→Nat)(h:∀n,m n<m (n+1)):∀n,n≤m n:=by
 intro n
 induction n with
 | zero=>omega
 | succ n ih=>have hh:=h n;omega
theorem scalar_bound_from_tight (D:ResidualData K X F C)(f:F)(mode:Bool)(b:Nat→K)
 (B:X→K)(R:Realization D f B)(x:X)(hB:0<B x)(P:PositiveWitness D)
 (W:WeakLawData K Law)(l:Law)(hLaw:W.weak (fun n=>Coord D f mode n (b n) x) l):
 ∃M:K,0≤M∧Ev (fun n=>AbsLE (b (R.m n)*(R.a n*R.a n)) M):=by
 obtain ⟨M,hM,hT⟩:=W.tight _ _ hLaw
 obtain ⟨N,hN⟩:=hT
 obtain ⟨J,hJ⟩:=R.conv (B x/2) (1/4) (div_pos _ _ hB (by grind)) (by grind)
 have hC:0≤2*M/B x:=div_nonneg _ _ (OrderedRing.mul_nonneg (by grind) hM) hB
 refine ⟨2*M/B x,hC,max N J,?_⟩
 intro n hn
 let A:(X→K)→Prop:=fun u=>Close (fun y=>(u y-D.H f y)/(R.a n*R.a n)) B (B x/2)
 let T:(X→K)→Prop:=fun u=>AbsLE (b (R.m n)*(u x-D.H f x)) M
 have h1:3/4<D.Pr f (R.m n) mode A:=by
   have h:=hJ n (by omega) mode
   change 1-1/4<D.Pr f (R.m n) mode A at h
   grind
 have h2:3/4<D.Pr f (R.m n) mode T:=by
   have hh:=increasing_ge R.m R.inc n
   have h:=hN (R.m n) (by omega)
   exact h
 have hInt:=pr_intersect D f (R.m n) mode A T
 have hp:0<D.Pr f (R.m n) mode (fun u=>A u∧T u):=by grind
 obtain ⟨u,hA,hT⟩:=P f (R.m n) mode _ hp
 have hAA:0<R.a n*R.a n:=OrderedRing.mul_pos (R.apos n) (R.apos n)
 have hCan:R.a n*R.a n*(R.a n*R.a n)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hA0:=hA x
 change -(B x/2)≤(u x-D.H f x)/(R.a n*R.a n)-B x∧(u x-D.H f x)/(R.a n*R.a n)-B x≤B x/2 at hA0
 have hA1:B x/2≤(u x-D.H f x)/(R.a n*R.a n):=by grind
 have hMul:=OrderedRing.mul_le_mul_of_nonneg_right hA1 (show 0≤R.a n*R.a n by grind)
 have hEq:(u x-D.H f x)/(R.a n*R.a n)*(R.a n*R.a n)=u x-D.H f x:=Field.div_mul_cancel (by grind)
 rw[hEq] at hMul
 have hEq2:B x/2*(R.a n*R.a n)=(R.a n*R.a n)*B x/2:=by grind
 rw[hEq2] at hMul
 have hL:(R.a n*R.a n)*B x/2≤u x-D.H f x:=hMul
 exact scale_bounded (R.a n*R.a n) (b (R.m n)) (u x-D.H f x) (B x) M hAA hB hM hL hT.2 hT.1
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scalar_bounded_subseq (a:Nat→K)(M:K)(h:Ev (fun n=>AbsLE (a n) M))(i:Nat→Nat)(hi:∀n,n≤i n):
 Ev (fun n=>AbsLE (a (i n)) M):=by
 obtain ⟨N,hN⟩:=h
 exact ⟨N,fun n hn=>hN (i n) (by have:=hi n;omega)⟩
theorem product_prob_limit (D:ResidualData K X F C)(f:F)(mode:Bool)(b:Nat→K)(B:X→K)(R:Realization D f B)
 (i:Nat→Nat)(hi:∀n,n≤i n)(s M:K)(hM:0≤M)
 (hBound:Ev (fun n=>AbsLE (b (R.m n)*(R.a n*R.a n)) M))
 (hLim:Lim (fun n=>b (R.m (i n))*(R.a (i n)*R.a (i n))) s)(x:X):
 ∀e δ:K,0<e→0<δ→Ev (fun n=>1-δ<Coord D f mode (R.m (i n)) (b (R.m (i n))) x (fun z=>AbsLE (z-s*B x) e)):=by
 intro e δ he hδ
 let M':K:=M+sq (B x)+1
 have hMp:0<M':=by unfold M';have:=sq_nonneg (B x);grind
 have hBL:AbsLE (B x) M':=by
   have h1:=sq_nonneg (B x-1/2)
   have h2:=sq_nonneg (B x+1/2)
   unfold AbsLE M' sq at *
   grind
 let h:=e/(4*M')
 have hh:0<h:=div_pos _ _ he (by have:=OrderedRing.mul_pos (show (0:K)<4 by grind) hMp;grind)
 have hCan:h*(4*M')=e:=Field.div_mul_cancel (by grind)
 obtain ⟨N,hN⟩:=scalar_bounded_subseq _ M hBound i hi
 obtain ⟨J,hJ⟩:=hLim h hh
 obtain ⟨H,hH⟩:=R.conv h δ hh hδ
 refine ⟨max N (max J H),?_⟩
 intro n hn
 let j:=i n
 let c:=b (R.m j)*(R.a j*R.a j)
 have hcb:AbsLE c M:=hN n (by omega)
 have hc:AbsLE c M':=by unfold AbsLE M' at *;have:=sq_nonneg (B x);grind
 have hErr:AbsLE (c-s) h:=hJ n (by omega)
 have hPr:=hH j (by unfold j;have:=hi n;omega) mode
 let E:(X→K)→Prop:=fun u=>Close (fun y=>(u y-D.H f y)/(R.a j*R.a j)) B h
 have hMono:=pr_mono D f (R.m j) mode E (fun u=>AbsLE (b (R.m j)*(u x-D.H f x)-s*B x) e) (by
   intro u hu
   have hU:=hu x
   have hP:=product_error c s ((u x-D.H f x)/(R.a j*R.a j)) (B x) M' h h (by grind) (by grind) (by grind) hc hBL hU hErr
   have hAA:0<R.a j*R.a j:=OrderedRing.mul_pos (R.apos j) (R.apos j)
   have hCan2:R.a j*R.a j*(R.a j*R.a j)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hEq:c*((u x-D.H f x)/(R.a j*R.a j))=b (R.m j)*(u x-D.H f x):=by unfold c;grind
   rw[hEq] at hP
   have hW:0≤M'*h:=OrderedRing.mul_nonneg (by grind) (by grind)
   unfold AbsLE
   grind)
 change 1-δ<D.Pr f (R.m j) mode (fun u=>AbsLE (b (R.m j)*(u x-D.H f x)-s*B x) e)
 exact Std.lt_of_lt_of_le hPr hMono
theorem deterministic_profile_limit (D:ResidualData K X F C)(f:F)(mode:Bool)(b:Nat→K)(B:X→K)
 (R:Realization D f B)(Selected:X→Prop)(x:X)(hx:Selected x)(hB:0<B x)(P:PositiveWitness D)
 (W:WeakLawData K Law)(L:X→Law)(hLaw:∀y,Selected y→W.weak (fun n=>Coord D f mode n (b n) y) (L y)):
 ∃s:K,∀y,Selected y→L y=W.dirac (s*B y):=by
 obtain ⟨M,hM,hBound⟩:=scalar_bound_from_tight D f mode b B R x hB P W (L x) (hLaw x hx)
 obtain ⟨i,s,hi,hLim⟩:=W.scalarCompact (fun n=>b (R.m n)*(R.a n*R.a n)) ⟨M,hM,hBound⟩
 refine ⟨s,?_⟩
 intro y hy
 have hI:∀n,n≤R.m (i n):=fun n=>Nat.le_trans (hi n) (increasing_ge R.m R.inc (i n))
 have h1:=W.subseq _ _ (fun n=>R.m (i n)) hI (hLaw y hy)
 have h2:=W.probToWeak (fun n=>Coord D f mode (R.m (i n)) (b (R.m (i n))) y) (s*B y)
    (product_prob_limit D f mode b B R i hi s M hM hBound hLim y)
 exact W.unique _ _ _ h1 h2
theorem no_nonzero_full_marginal (D:ResidualData K X F C)(f:F)(mode:Bool)(b:Nat→K)(P Q:X→K)
 (RP:Realization D f P)(RQ:Realization D f Q)(Selected:X→Prop)(x y:X)
 (hx:Selected x)(hy:Selected y)(hPx:0<P x)(hPy:P y=0)(hQy:0<Q y)(A:PositiveWitness D)
 (W:WeakLawData K Law)(L:X→Law)(hLaw:∀z,Selected z→W.weak (fun n=>Coord D f mode n (b n) z) (L z)):
 ∀z,Selected z→L z=W.dirac 0:=by
 obtain ⟨r,hr⟩:=deterministic_profile_limit D f mode b P RP Selected x hx hPx A W L hLaw
 obtain ⟨s,hs⟩:=deterministic_profile_limit D f mode b Q RQ Selected y hy hQy A W L hLaw
 have hEq:∀z,Selected z→r*P z=s*Q z:=fun z hz=>W.diracInj _ _ ((hr z hz).symm.trans (hs z hz))
 have hSy:=hEq y hy
 rw[hPy] at hSy
 have hs0:s=0:=by
   by_cases h:s=0
   · exact h
   · have hh:s*Q y≠0:=by grind
     grind
 intro z hz
 have hh:=hEq z hz
 rw[hs0] at hh
 have hzero:r*P z=0:=by grind
 rw[hr z hz,hzero]
#print axioms PeelingLaws.scalar_bound_from_tight
#print axioms PeelingLaws.product_prob_limit
#print axioms PeelingLaws.deterministic_profile_limit
#print axioms PeelingLaws.no_nonzero_full_marginal

theorem eta_scaled_diverges (D:ResidualData K X F C)(f:F)(mode:Bool)(B:X→K)(R:Realization D f B)
 (x:X)(hB:0<B x)(hEta:∀n,0<D.eta n)(C0 δ:K)(hC:0<C0)(hδ:0<δ):
 Ev (fun n=>1-δ<D.Pr f (R.m n) mode (fun u=>C0<(u x-D.H f x)/D.eta (R.m n))):=by
 let e:=B x/(4*C0)
 have he:0<e:=div_pos _ _ hB (OrderedRing.mul_pos (by grind) hC)
 obtain ⟨N,hN⟩:=R.etaLim e he
 obtain ⟨J,hJ⟩:=R.conv (B x/2) δ (div_pos _ _ hB (by grind)) hδ
 refine ⟨max N J,?_⟩
 intro n hn
 have hPr:=hJ n (by omega) mode
 have hSmall:=hN n (by omega)
 let A:(X→K)→Prop:=fun u=>Close (fun y=>(u y-D.H f y)/(R.a n*R.a n)) B (B x/2)
 have hMono:=pr_mono D f (R.m n) mode A (fun u=>C0<(u x-D.H f x)/D.eta (R.m n)) (by
   intro u hu
   have hp:0<R.a n*R.a n:=OrderedRing.mul_pos (R.apos n) (R.apos n)
   have hEq:D.eta (R.m n)/(R.a n*R.a n)*(R.a n*R.a n)=D.eta (R.m n):=Field.div_mul_cancel (by grind)
   have hSmall':D.eta (R.m n)/(R.a n*R.a n)≤e:=by have h:=hSmall.2;grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hSmall' (show 0≤R.a n*R.a n by grind)
   rw[hEq] at hM
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hM (show 0≤C0 by grind)
   have hc:e*(4*C0)=B x:=Field.div_mul_cancel (by grind)
   have hP:=OrderedRing.mul_pos hp hB
   have hA:=hu x
   have hA':B x/2≤(u x-D.H f x)/(R.a n*R.a n):=by dsimp at hA;grind
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hA' (show 0≤R.a n*R.a n by grind)
   rw[Field.div_mul_cancel (x:=u x-D.H f x) (y:=R.a n*R.a n) (by grind)] at h2
   have hEq1:C0*(e*(R.a n*R.a n))=B x*(R.a n*R.a n)/4:=by grind
   rw[hEq1] at h1
   have hEq2:B x/2*(R.a n*R.a n)=B x*(R.a n*R.a n)/2:=by grind
   rw[hEq2] at h2
   have hL:C0*D.eta (R.m n)<u x-D.H f x:=by grind
   have hi:0<(D.eta (R.m n))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (hEta _)
   have h3:=OrderedRing.mul_lt_mul_of_pos_right hL hi
   have hCan:D.eta (R.m n)*(D.eta (R.m n))⁻¹=1:=Field.mul_inv_cancel (by have:=hEta (R.m n);grind)
   have hEq3:C0*D.eta (R.m n)*(D.eta (R.m n))⁻¹=C0:=by grind
   rw[hEq3] at h3
   rw[Field.div_eq_mul_inv]
   exact h3)
 exact Std.lt_of_lt_of_le hPr hMono
theorem positive_scale_not_tight (D:ResidualData K X F C)(f:F)(mode:Bool)(B:X→K)(R:Realization D f B)
 (x:X)(hB:0<B x)(hEta:∀n,0<D.eta n)(b:Nat→K)
 (hGrowth:∀M:K,Ev (fun n=>M<b n*D.eta n))(P:PositiveWitness D):
 ¬∃M:K,0≤M∧Ev (fun n=>3/4<Coord D f mode n (b n) x (fun z=>AbsLE z M)):=by
 intro h
 obtain ⟨M,hM,N,hN⟩:=h
 obtain ⟨J,hJ⟩:=eta_scaled_diverges D f mode B R x hB hEta 1 (1/4) (by grind) (by grind)
 obtain ⟨L,hL⟩:=hGrowth (M+1)
 let n:=max N (max J L)
 have hIdx:=increasing_ge R.m R.inc n
 have h0:N≤n:=by unfold n;omega
 have hT:=hN (R.m n) (Nat.le_trans h0 hIdx)
 have hP:=hJ n (by unfold n;omega)
 let A:(X→K)→Prop:=fun u=>1<(u x-D.H f x)/D.eta (R.m n)
 let S:(X→K)→Prop:=fun u=>AbsLE (b (R.m n)*(u x-D.H f x)) M
 have hT':3/4<D.Pr f (R.m n) mode S:=hT
 have hP':3/4<D.Pr f (R.m n) mode A:=by change 1-1/4<D.Pr f (R.m n) mode A at hP;grind
 have hInt:=pr_intersect D f (R.m n) mode A S
 have hPos:0<D.Pr f (R.m n) mode (fun u=>A u∧S u):=by grind
 obtain ⟨u,hA,hS⟩:=P f (R.m n) mode _ hPos
 have hL0:L≤n:=by unfold n;omega
 have hG:=hL (R.m n) (Nat.le_trans hL0 hIdx)
 have hG0:0<b (R.m n)*D.eta (R.m n):=by grind
 have h1:=OrderedRing.mul_lt_mul_of_pos_left (show 1<(u x-D.H f x)/D.eta (R.m n) from hA) hG0
 have hCan:D.eta (R.m n)*(D.eta (R.m n))⁻¹=1:=Field.mul_inv_cancel (by have:=hEta (R.m n);grind)
 have hEq:b (R.m n)*D.eta (R.m n)*((u x-D.H f x)/D.eta (R.m n))=b (R.m n)*(u x-D.H f x):=by grind
 rw[hEq] at h1
 have hh:=hS.2
 grind
theorem residual_obstruction (D:ResidualData K X F C)(hScale:Lim D.scale 0)(hEta:∀m,0≤D.eta m)
 (P Q:X→K)(i j:Nat→Nat)(hP:UniformLim (fun n=>D.B (D.code (i n))) P)
 (hQ:UniformLim (fun n=>D.B (D.code (j n))) Q)
 (x y:X)(hx:0<P x)(hy:P y=0)(hQy:0<Q y)
 (A:PositiveWitness D)(W:WeakLawData K Law):
 D.Dense (fun f=>∀i k,event D i k f)∧
 ∀f,(∀i k,event D i k f)→∀(mode:Bool)(b:Nat→K)(L:X→Law),
 (∀z,W.weak (fun n=>Coord D f mode n (b n) z) (L z))→∀z,L z=W.dirac 0:=by
 refine ⟨dense_residual D,?_⟩
 intro f hRes mode b L hLaw
 obtain ⟨RP⟩:=realize_profile D f hRes hScale hEta i P hP
 obtain ⟨RQ⟩:=realize_profile D f hRes hScale hEta j Q hQ
 intro z
 exact no_nonzero_full_marginal D f mode b P Q RP RQ (fun _=>True) x y trivial trivial hx hy hQy A W L (fun z _=>hLaw z) z trivial
end PeelingLaws
#print axioms PeelingLaws.eta_scaled_diverges
#print axioms PeelingLaws.positive_scale_not_tight
#print axioms PeelingLaws.residual_obstruction

