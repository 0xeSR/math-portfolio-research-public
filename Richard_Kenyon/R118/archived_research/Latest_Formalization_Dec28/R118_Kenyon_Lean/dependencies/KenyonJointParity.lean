import KenyonMarginChamber
import KenyonComplexSquarefree

namespace KenyonComplexEmbedding
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonComplexCompact KenyonComplexRoots KenyonComplexSquarefree
variable {K F:Type} [Field K] [Field F]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
def embed (c:Coords K F)(x:K):F:=c.ofParts x 0
theorem embed_zero (c:Coords K F):embed c 0=0:=by
 apply coord_ext c
 · rw[c.zero_re];exact c.re_mk _ _
 · rw[c.zero_im];exact c.im_mk _ _
theorem embed_one (c:Coords K F):embed c 1=1:=by
 apply coord_ext c
 · rw[c.one_re];exact c.re_mk _ _
 · rw[c.one_im];exact c.im_mk _ _
theorem embed_add (c:Coords K F)(x y:K):embed c (x+y)=embed c x+embed c y:=by
 apply coord_ext c
 · unfold embed;rw[c.add_re,c.re_mk,c.re_mk,c.re_mk]
 · unfold embed;rw[c.add_im,c.im_mk,c.im_mk,c.im_mk];grind
theorem embed_mul (c:Coords K F)(x y:K):embed c (x*y)=embed c x*embed c y:=by
 apply coord_ext c
 · unfold embed;rw[c.mul_re,c.re_mk,c.re_mk,c.re_mk,c.im_mk,c.im_mk];grind
 · unfold embed;rw[c.mul_im,c.re_mk,c.re_mk,c.im_mk,c.im_mk,c.im_mk];grind
theorem embed_inj (c:Coords K F)(x y:K)(h:embed c x=embed c y):x=y:=by
 have hh:=congrArg c.re h
 unfold embed at hh
 rw[c.re_mk,c.re_mk] at hh
 exact hh
theorem embed_div (c:Coords K F)(x y:K):embed c (x/y)=embed c x/embed c y:=by
 by_cases hy:y=0
 · subst y
   have h:x/(0:K)=0:=by grind
   rw[h,embed_zero];grind
 · have hz:embed c y≠0:=by
     intro h;rw[←embed_zero c] at h;exact hy (embed_inj c _ _ h)
   have h1:(x/y)*y=x:=by grind
   have h2:=congrArg (embed c) h1
   rw[embed_mul] at h2
   grind
theorem embedding (c:Coords K F):ScalarInclusion (embed c):=
 ⟨embed_zero c,embed_one c,embed_add c,embed_mul c,embed_div c⟩
def mapPoly (c:Coords K F)(p:PolyCoeff K):PolyCoeff F:=fun i=>embed c (p i)
theorem embed_shift (c:Coords K F)(p:PolyCoeff K):mapPoly c (shiftPoly p)=shiftPoly (mapPoly c p):=by
 funext i;cases i with
 |zero=>exact embed_zero c
 |succ i=>rfl
theorem embed_rootPoly (c:Coords K F)(ls:List K):mapPoly c (rootPoly ls)=rootPoly (ls.map (embed c)):=by
 induction ls with
 |nil=>
   funext i
   change embed c (onePoly (F:=K) i)=onePoly (F:=F) i
   unfold onePoly;split
   · exact embed_one c
   · exact embed_zero c
 |cons h ls ih=>
   funext i
   change embed c (shiftPoly (rootPoly ls) i-h*rootPoly ls i)=shiftPoly (rootPoly (ls.map (embed c))) i-embed c h*rootPoly (ls.map (embed c)) i
   rw[inclusion_sub _ (embedding c),embed_mul]
   have hs:=congrFun (embed_shift c (rootPoly ls)) i
   change embed c (shiftPoly (rootPoly ls) i)=shiftPoly (mapPoly c (rootPoly ls)) i at hs
   rw[hs,ih]
   have hi:=congrFun ih i
   exact congrArg (fun x=>shiftPoly (rootPoly (ls.map (embed c))) i-embed c h*x) hi
theorem embed_delta (c:Coords K F)(R C:Nat→K)(i:Nat):
 embed c (delta R C i)=delta (fun j=>embed c (R j)) (fun j=>embed c (C j)) i:=by
 unfold delta
 rw[inclusion_sub _ (embedding c),inclusion_prefix _ (embedding c),inclusion_prefix _ (embedding c)]
theorem PR_embed (c:Coords K F)(R C:Nat→K)(m:Nat):
 (PR R C m).map (embed c)=PR (fun j=>embed c (R j)) (fun j=>embed c (C j)) m:=by
 unfold PR
 rw[List.map_map]
 apply List.map_congr_left
 intro i _
 exact embed_delta c R C (i+1)
theorem QR_embed (c:Coords K F)(R C:Nat→K)(m:Nat):
 (QR R C m).map (embed c)=QR (fun j=>embed c (R j)) (fun j=>embed c (C j)) m:=by
 unfold QR;rw[List.map_map]
 apply List.map_congr_left
 intro i _
 change embed c (delta R C i+R i)=_
 rw[embed_add,embed_delta]
theorem embed_PP (c:Coords K F)(R C:Nat→K)(m:Nat):
 mapPoly c (PP R C m)=PP (fun j=>embed c (R j)) (fun j=>embed c (C j)) m:=by
 unfold PP;rw[embed_rootPoly,PR_embed]
theorem embed_QQ (c:Coords K F)(R C:Nat→K)(m:Nat):
 mapPoly c (QQ R C m)=QQ (fun j=>embed c (R j)) (fun j=>embed c (C j)) m:=by
 unfold QQ;rw[embed_rootPoly,QR_embed]
theorem embed_DD (c:Coords K F)(R C:Nat→K)(m:Nat):
 mapPoly c (DD R C m)=DD (fun j=>embed c (R j)) (fun j=>embed c (C j)) m:=by
 funext i;unfold mapPoly DD
 rw[inclusion_sub _ (embedding c)]
 have h1:=congrFun (embed_PP c R C m) i
 have h2:=congrFun (embed_QQ c R C m) i
 change embed c (PP R C m i)=_ at h1
 change embed c (QQ R C m i)=_ at h2
 rw[h1,h2]
theorem embed_NN (c:Coords K F)(R C:Nat→K)(m:Nat):
 mapPoly c (NN R C m)=NN (fun j=>embed c (R j)) (fun j=>embed c (C j)) m:=by
 funext i;unfold mapPoly NN
 rw[inclusion_sub _ (embedding c)]
 have h1:=congrFun (embed_PP c R C m) i
 have h2:=congrFun (embed_shift c (DD R C m)) i
 rw[embed_DD] at h2
 change embed c (PP R C m i)=_ at h1
 change embed c (shiftPoly (DD R C m) i)=_ at h2
 rw[h1,h2]
theorem embed_FPoly (c:Coords K F)(R C:Nat→K)(m:Nat)(T:K):
 mapPoly c (FPoly R C m T)=FPoly (fun j=>embed c (R j)) (fun j=>embed c (C j)) m (embed c T):=by
 funext i;unfold mapPoly FPoly
 rw[inclusion_sub _ (embedding c),embed_mul]
 have h1:=congrFun (embed_DD c R C m) i
 have h2:=congrFun (embed_NN c R C m) i
 change embed c (DD R C m i)=_ at h1
 change embed c (NN R C m i)=_ at h2
 rw[h1,h2]
theorem embed_eval (c:Coords K F)(p:PolyCoeff K)(d:Nat)(x:K):
 embed c (evalPoly p d x)=evalPoly (mapPoly c p) d (embed c x):=by
 unfold evalPoly
 rw[inclusion_prefix _ (embedding c)]
 apply prefix_agree
 intro i hi
 rw[embed_mul,inclusion_pow _ (embedding c)]
 rfl
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem cconv_embed (c:Coords K F)(f:Nat→K)(a:K)(h:Conv f a):CConv c (fun k=>embed c (f k)) (embed c a):=by
 refine ⟨?_,?_⟩
 · unfold embed;simpa only[c.re_mk] using h
 · unfold embed;simpa only[c.im_mk] using (conv_const (0:K))
def AllComplexSimple (c:Coords K F)(p:PolyCoeff K)(d:Nat):Prop:=
 ∀z,evalPoly (mapPoly c p) d z=0→derivEval (mapPoly c p) d z≠0
theorem complex_simple_stable_real_coeff (sup:SupExists (K:=K))(c:Coords K F)(d:Nat)(ps:Nat→PolyCoeff K)(p:PolyCoeff K)
 (hC:∀i,i≤d→Conv (fun k=>ps k i) (p i))(hLead:p d≠0)(hSimple:AllComplexSimple c p d):
 ∃N:Nat,∀k,N≤k→AllComplexSimple c (ps k) d:=by
 have hCoe:∀i:Fin (d+1),CConv c (fun k=>sliceCoeff (mapPoly c (ps k)) d i) (sliceCoeff (mapPoly c p) d i):=
   fun i=>cconv_embed c _ _ (hC i.val (by have h:=i.isLt;omega))
 have hL:sliceCoeff (mapPoly c p) d (Fin.last d)≠0:=by
   change embed c (p d)≠0
   intro h;rw[←embed_zero c] at h;exact hLead (embed_inj c _ _ h)
 have hS:SimpleComplex d (sliceCoeff (mapPoly c p) d):=by
   intro z hz
   rw[source_eval_horner] at hz
   rw[source_deriv_horner]
   exact hSimple z hz
 obtain ⟨N,hN⟩:=complex_squarefree_stable sup c d _ _ hCoe hL hS
 refine ⟨N,?_⟩
 intro k hk z h
 have hs:=hN k hk z
 rw[source_eval_horner,source_deriv_horner] at hs
 exact hs h
theorem complex_simple_open_real_coeff (sup:SupExists (K:=K))(c:Coords K F)(d:Nat)(p:PolyCoeff K)
 (hLead:p d≠0)(hSimple:AllComplexSimple c p d):
 ∃δ:K,0<δ∧∀q:PolyCoeff K,(∀i,i≤d→Bound δ (q i-p i))→AllComplexSimple c q d:=by
 by_cases h:∃δ:K,0<δ∧∀q:PolyCoeff K,(∀i,i≤d→Bound δ (q i-p i))→AllComplexSimple c q d
 · exact h
 · exfalso
   obtain ⟨es,hes,he⟩:=positive_null_from_sup sup
   have hBad:∀k,∃q:PolyCoeff K,(∀i,i≤d→Bound (es k) (q i-p i))∧¬AllComplexSimple c q d:=by
     intro k
     by_cases hh:∃q:PolyCoeff K,(∀i,i≤d→Bound (es k) (q i-p i))∧¬AllComplexSimple c q d
     · exact hh
     · exfalso;apply h;refine ⟨es k,hes k,?_⟩
       intro q hq
       by_cases hs:AllComplexSimple c q d
       · exact hs
       · exact False.elim (hh ⟨q,hq,hs⟩)
   let ps:Nat→PolyCoeff K:=fun k=>Classical.choose (hBad k)
   have hps:∀k,(∀i,i≤d→Bound (es k) (ps k i-p i))∧¬AllComplexSimple c (ps k) d:=fun k=>Classical.choose_spec (hBad k)
   have hC:∀i,i≤d→Conv (fun k=>ps k i) (p i):=fun i hi=>conv_by_bound _ _ _ he (fun k=>(hps k).1 i hi)
   obtain ⟨N,hN⟩:=complex_simple_stable_real_coeff sup c d ps p hC hLead hSimple
   exact (hps N).2 (hN N (by omega))
end KenyonComplexEmbedding
#print axioms KenyonComplexEmbedding.embed_FPoly
#print axioms KenyonComplexEmbedding.complex_simple_open_real_coeff

namespace KenyonComplexTransport
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenBase KenyonEvenTransport KenyonComplexCompact KenyonComplexRoots KenyonComplexSquarefree KenyonComplexEmbedding
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coord_neg (c:Coords K F)(x:F):c.re (-x)= -c.re x∧c.im (-x)= -c.im x:=by
 have h:x+(-x)=0:=by grind
 have h1:=congrArg c.re h
 have h2:=congrArg c.im h
 rw[c.add_re,c.zero_re] at h1;rw[c.add_im,c.zero_im] at h2
 grind
theorem cconv_neg (c:Coords K F)(f:Nat→F)(a:F)(h:CConv c f a):CConv c (fun i=> -f i) (-a):=by
 refine ⟨?_,?_⟩
 · have h1:=conv_neg _ _ h.1
   simpa only[(coord_neg c _).1] using h1
 · have h1:=conv_neg _ _ h.2
   simpa only[(coord_neg c _).2] using h1
theorem cconv_sub (c:Coords K F)(f g:Nat→F)(a b:F)(hf:CConv c f a)(hg:CConv c g b):
 CConv c (fun i=>f i-g i) (a-b):=by
 have h:=cconv_add c _ _ _ _ hf (cconv_neg c _ _ hg)
 have h1:(fun i=>f i+(-g i))=(fun i=>f i-g i):=by funext i;grind
 have h2:a+(-b)=a-b:=by grind
 rw[h1,h2] at h;exact h
def nsq (c:Coords K F)(z:F):K:=c.re z*c.re z+c.im z*c.im z
theorem inv_formulas (c:Coords K F)(x:F):
 c.re x⁻¹=c.re x*(nsq c x)⁻¹∧c.im x⁻¹= -(c.im x)*(nsq c x)⁻¹:=by
 by_cases hx:x=0
 · subst x;have h:(0:F)⁻¹=0:=by grind
   rw[h,c.zero_re,c.zero_im];unfold nsq
   rw[c.zero_re,c.zero_im];grind
 · have hN:0<nsq c x:=(coord_inv_sq c x hx).1
   have hcan:x*x⁻¹=1:=Field.mul_inv_cancel hx
   have hr:=congrArg c.re hcan
   have hi:=congrArg c.im hcan
   rw[c.mul_re,c.one_re] at hr
   rw[c.mul_im,c.one_im] at hi
   have h1:c.re x⁻¹*nsq c x=c.re x:=by unfold nsq;grind
   have h2:c.im x⁻¹*nsq c x= -c.im x:=by unfold nsq;grind
   have h3:nsq c x≠0:=by grind
   grind
theorem cconv_inv_nonzero (c:Coords K F)(f:Nat→F)(x:F)(hx:x≠0)(h:CConv c f x):
 CConv c (fun k=>(f k)⁻¹) x⁻¹:=by
 have hN:Conv (fun i=>nsq c (f i)) (nsq c x):=
   conv_add _ _ _ _ (conv_mul _ _ _ _ h.1 h.1) (conv_mul _ _ _ _ h.2 h.2)
 have hInv:Conv (fun i=>(nsq c (f i))⁻¹) (nsq c x)⁻¹:=conv_inv_positive _ _ ((coord_inv_sq c x hx).1) hN
 refine ⟨?_,?_⟩
 · have h1:=conv_mul _ _ _ _ h.1 hInv
   simpa only[(inv_formulas c _).1] using h1
 · have h1:=conv_mul _ _ _ _ (conv_neg _ _ h.2) hInv
   simpa only[(inv_formulas c _).2] using h1
theorem complex_mobius_derivative_nonzero (sup:SupExists (K:=K))(c:Coords K F)(a T x:F)(m:Nat)(hm:2≤m)(hA:(m:F)*a=1)(ha:a≠0)(hx:x≠a)
 (hRoot:evalPoly (transPoly a T m) (m-1) (x/(x-a))=0)
 (hSimple:derivEval (transPoly a T m) (m-1) (x/(x-a))≠0):
 derivEval (FPoly (uniformSpoke a m) (uniformSpoke a m) m T) (m-1) x≠0:=by
 let d:=m-1
 let p:=FPoly (uniformSpoke a m) (uniformSpoke a m) m T
 let q:=transPoly a T m
 let z:=x/(x-a)
 have hp:evalPoly p d x=0:=by
   unfold p d
   rw[eval_mobius a T x m (by omega) hA ha hx,hRoot];grind
 obtain ⟨eps,hes,he⟩:=positive_null_from_sup sup
 classical
 have hE:=cconv_embed c eps 0 he
 rw[embed_zero] at hE
 let xs:Nat→F:=if c.re a≤c.re x then fun k=>x+embed c (eps k) else fun k=>x-embed c (eps k)
 have hxs:CConv c xs x:=by
   unfold xs
   split
   · have h:=cconv_add c _ _ _ _ (cconv_const c x) hE
     have hh:x+0=x:=by grind
     rw[hh] at h;exact h
   · have h:=cconv_sub c _ _ _ _ (cconv_const c x) hE
     have hh:x-0=x:=by grind
     rw[hh] at h;exact h
 have hxa:∀k,xs k≠a:=by
   intro k h
   have hh:=hes k
   have h1:=congrArg c.re h
   unfold xs at h1
   split at h1
   · rw[c.add_re] at h1;unfold embed at h1;rw[c.re_mk] at h1;grind
   · change c.re (x-embed c (eps k))=c.re a at h1
     have heq:x-embed c (eps k)=x+(-embed c (eps k)):=by grind
     rw[heq,c.add_re,(coord_neg c _).1] at h1
     unfold embed at h1;rw[c.re_mk] at h1;grind
 have hxx:∀k,xs k≠x:=by
   intro k h
   have hE:embed c (eps k)≠0:=by
     intro hz;rw[←embed_zero c] at hz
     have h1:=embed_inj c _ _ hz
     have h2:=hes k
     grind
   unfold xs at h
   split at h <;> grind
 let zs:Nat→F:=fun k=>xs k/(xs k-a)
 have hzd:CConv c (fun k=>xs k-a) (x-a):=cconv_sub c _ _ _ _ hxs (cconv_const c a)
 have hzs:CConv c zs z:=by
   have hh:=cconv_mul c _ _ _ _ hxs (cconv_inv_nonzero c _ _ (by grind) hzd)
   have hf:(fun i=>xs i*(xs i-a)⁻¹)=zs:=by funext i;unfold zs;grind
   have hz:x*(x-a)⁻¹=z:=by unfold z;grind
   rw[hf,hz] at hh;exact hh
 let Dp:=fun k=>diffP d (sliceCoeff p d) (xs k) x
 let Dq:=fun k=>diffP d (sliceCoeff q d) (zs k) z
 have hDp:CConv c Dp (diffP d (sliceCoeff p d) x x):=
   cconv_diff c d _ _ xs (fun _=>x) x x (fun i=>cconv_const c _) hxs (cconv_const c x)
 have hDq:CConv c Dq (diffP d (sliceCoeff q d) z z):=
   cconv_diff c d _ _ zs (fun _=>z) z z (fun i=>cconv_const c _) hzs (cconv_const c z)
 rw[source_deriv_horner] at hDp hDq
 have heq:∀k,(xs k-a)*(x-a)*Dp k= -a*a*(xs k-a)^d*Dq k:=by
    intro k
    have hP:=divided_difference d (sliceCoeff p d) (xs k) x
    rw[source_eval_horner,source_eval_horner,hp] at hP
    have hQ:=divided_difference d (sliceCoeff q d) (zs k) z
    rw[source_eval_horner,source_eval_horner] at hQ
    change evalPoly q d z=0 at hRoot
    rw[hRoot] at hQ
    have hM:evalPoly p d (xs k)=a*(xs k-a)^d*evalPoly q d (zs k):=
      eval_mobius a T (xs k) m (by omega) hA ha (hxa k)
    have hzs1:zs k*(xs k-a)=xs k:=by unfold zs;have hn:=hxa k;grind
    have hz1:z*(x-a)=x:=by unfold z;grind
    have hdz:(zs k-z)*(xs k-a)*(x-a)= -a*(xs k-x):=by grind
    change evalPoly p d (xs k)-0=(xs k-x)*Dp k at hP
    change evalPoly q d (zs k)-0=(zs k-z)*Dq k at hQ
    have hMult:=congrArg (fun y=>y*(xs k-a)*(x-a)) hP
    rw[hM] at hMult
    have hMulQ:evalPoly q d (zs k)*(xs k-a)*(x-a)= -a*(xs k-x)*Dq k:=by grind
    have hc:(xs k-x)≠0:=by have hn:=hxx k;grind
    have hM':(xs k-x)*((xs k-a)*(x-a)*Dp k)=(xs k-x)*(-a*a*(xs k-a)^d*Dq k):=by grind
    grind
 have hA1:=cconv_mul c _ _ _ _ (cconv_mul c _ _ _ _ hzd (cconv_const c (x-a))) hDp
 have hA2:=cconv_mul c _ _ _ _ (cconv_mul c _ _ _ _ (cconv_const c (-a*a)) (cconv_pow c _ _ hzd d)) hDq
 have heqF:(fun k=>(xs k-a)*(x-a)*Dp k)=(fun k=> -a*a*(xs k-a)^d*Dq k):=funext heq
 rw[heqF] at hA1
 have heqL:=cconv_unique c _ _ _ hA1 hA2
 change derivEval p d x≠0
 intro hzero
 rw[hzero] at heqL
 have hn:=pow_nonzero (x-a) (by grind) d
 change derivEval q d z≠0 at hSimple
 grind
end KenyonComplexTransport
#print axioms KenyonComplexTransport.complex_mobius_derivative_nonzero

namespace KenyonComplexUniformBase
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Symmetric R118Simple KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenBase KenyonEvenTransport KenyonComplexCompact KenyonComplexRoots KenyonComplexSquarefree KenyonComplexEmbedding KenyonComplexTransport
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem embed_transPoly (c:Coords K F)(a T:K)(m:Nat):mapPoly c (transPoly a T m)=transPoly (embed c a) (embed c T) m:=by
 funext i;unfold mapPoly transPoly
 split
 · rw[inclusion_sub _ (embedding c),embed_mul,inclusion_nat _ (embedding c)]
 · exact embed_zero c
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem embed_nonzero (c:Coords K F)(a:K)(ha:a≠0):embed c a≠0:=by
 intro h;rw[←embed_zero c] at h;exact ha (embed_inj c _ _ h)
theorem complex_trans_base_simple (c:Coords K F)(a:K)(ha:0<a)(m:Nat)(hm:2≤m):
 AllComplexSimple c (transPoly a (a*((m:K)-1)/2) m) (m-1):=by
 have hcast:=uniform_cast (K:=K) m hm
 have hF1:(m:F)≠0:=by
   have h:=embed_nonzero c (m:K) (by grind)
   rw[inclusion_nat _ (embedding c)] at h
   exact h
 have hF2:(m:F)-1≠0:=by
   have h:=embed_nonzero c ((m:K)-1) (by grind)
   rw[inclusion_sub _ (embedding c),inclusion_nat _ (embedding c),embed_one] at h
   exact h
 have hF3:(m:F)+1≠0:=by
   have h:=embed_nonzero c ((m:K)+1) (by grind)
   rw[embed_add,inclusion_nat _ (embedding c),embed_one] at h
   exact h
 have hF4:(2:F)≠0:=by
   have h:=embed_nonzero c (2:K) (by grind)
   have h2:embed c (2:K)=(2:F):=by
     have hK:(2:K)=1+1:=by grind
     rw[hK,embed_add,embed_one];grind
   rw[h2] at h;exact h
 have hT:embed c (a*((m:K)-1)/2)=embed c a*((m:F)-1)/2:=by
   rw[(embedding c).div,embed_mul,inclusion_sub _ (embedding c),inclusion_nat _ (embedding c),embed_one]
   have hK:(2:K)=1+1:=by grind
   rw[hK,embed_add,embed_one];grind
 have hna:=embed_nonzero c a (by grind)
 intro z hz
 rw[embed_transPoly,hT,trans_base _ _ hF4,eval_scale,eval_g_poly m (by omega)] at hz
 have hg:symG m z=0:=by grind
 rw[embed_transPoly,hT,trans_base _ _ hF4,deriv_eval_scale,←symGD_is_derivEval m hm]
 have hS:=g_all_roots_simple m hm hF1 hF2 hF3 hF4 z hg
 grind
theorem joint_trans_coeff_stable (sup:SupExists (K:=K))(c:Coords K F)(a:K)(ha:0<a)(m:Nat)(hm:2≤m)(he:m%2=0):
 ∃T:K,0<T∧T<a*((m:K)-1)∧T≠a*((m:K)-1)/2∧
 exactDegree (transPoly a T m) (m-1)∧
 AllComplexSimple c (transPoly a T m) (m-1)∧
 ∃r:V (K:=K) 1,SourceRealRoots (transPoly a T m) (m-1) r∧r 0≠1:=by
 classical
 let t0:=a*((m:K)-1)/2
 have hcast:=uniform_cast (K:=K) m hm
 have ht:0<t0:=by unfold t0;have h:=OrderedRing.mul_pos ha (show 0<(m:K)-1 by grind);grind
 have hcastm:((m-1:Nat):K)=(m:K)-1:=by
   have he:m=(m-1)+1:=by omega
   have hc:=congrArg (fun i:Nat=>(i:K)) he
   rw[Semiring.natCast_succ] at hc;grind
 have hLead:transPoly a t0 m (m-1)≠0:=by
   unfold transPoly t0;rw[if_pos (by omega),hcastm];grind
 obtain ⟨δ,hδ,hNear⟩:=source_real_root_count_open sup (transPoly a t0 m) (m-1) hLead (fun _:Fin 1=>1) (trans_even_at_base a ha m hm he)
 obtain ⟨γ,hγ,hNearC⟩:=complex_simple_open_real_coeff sup c (m-1) (transPoly a t0 m) hLead (complex_trans_base_simple c a ha m hm)
 obtain ⟨b,hb,hbδ,hbγ⟩:=SmartLiftedTouch.positive_small δ γ hδ hγ
 let e:K:=if b≤t0 then b/2 else t0/2
 have hePos:0<e:=by unfold e;split <;> grind
 have heLt:e<t0:=by unfold e;split <;> grind
 have heD:e≤δ:=by unfold e;split <;> grind
 have heG:e≤γ:=by unfold e;split <;> grind
 let T:=t0-e
 have hTp:0<T:=by unfold T;grind
 have hTb:T<a*((m:K)-1):=by unfold T t0;grind
 have hTne:T≠a*((m:K)-1)/2:=by unfold T t0;grind
 have hClose:∀ρ:K,e≤ρ→∀i,i≤m-1→Bound ρ (transPoly a T m i-transPoly a t0 m i):=by
   intro ρ hρ i hi;unfold transPoly;rw[if_pos (by omega)];unfold T Bound;grind
 obtain ⟨r,hr⟩:=hNear (transPoly a T m) (hClose δ heD)
 refine ⟨T,hTp,hTb,hTne,⟨trans_degree a T m (by omega),?_⟩,hNearC _ (hClose γ heG),r,hr,?_⟩
 · unfold transPoly;rw[if_pos (by omega),hcastm];grind
 · intro hz
   have hR:evalPoly (transPoly a T m) (m-1) 1=0:=hr.2.1 1 |>.mpr ⟨0,hz.symm⟩
   rw[trans_eval_one a T m (by omega)] at hR
   grind
theorem uniform_complex_simple_from_trans (sup:SupExists (K:=K))(c:Coords K F)(a T:K)(m:Nat)(hm:2≤m)
 (hA:(m:K)*a=1)(_ha:0<a)(hT:T+a≠1)(hSimple:AllComplexSimple c (transPoly a T m) (m-1)):
 AllComplexSimple c (FPoly (uniformSpoke a m) (uniformSpoke a m) m T) (m-1):=by
 have haF:=embed_nonzero c a (by grind)
 have hAF:(m:F)*embed c a=1:=by
   have h:=congrArg (embed c) hA
   rw[embed_mul,inclusion_nat _ (embedding c),embed_one] at h
   exact h
 have hTF:embed c T+embed c a≠1:=by
   intro h;rw[←embed_add,←embed_one c] at h;exact hT (embed_inj c _ _ h)
 have hu:(fun i=>embed c (uniformSpoke a m i))=uniformSpoke (embed c a) m:=by
   funext i;unfold uniformSpoke;split
   · rfl
   · exact embed_zero c
 intro x hx
 rw[embed_FPoly,hu] at hx
 rw[embed_FPoly,hu]
 have hxa:x≠embed c a:=by
   intro he;subst x
   rw[uniform_eval _ _ _ m (by omega) hAF] at hx
   have hz:((embed c a)-(embed c a))^m=0:=by
     have h0:embed c a-embed c a=0:=by grind
     rw[h0]
     cases m with
     |zero=>omega
     |succ m=>rw[Semiring.pow_succ];grind
   rw[hz] at hx
   have hp:=pow_nonzero (embed c a) haF m
   grind
 rw[eval_mobius _ _ _ m (by omega) hAF haF hxa] at hx
 have hPow:=pow_nonzero (x-embed c a) (by grind) (m-1)
 have hRoot:evalPoly (transPoly (embed c a) (embed c T) m) (m-1) (x/(x-embed c a))=0:=by grind
 have hS:derivEval (transPoly (embed c a) (embed c T) m) (m-1) (x/(x-embed c a))≠0:=by
   rw[←embed_transPoly c a T m]
   apply hSimple (x/(x-embed c a))
   rw[embed_transPoly]
   exact hRoot
 exact complex_mobius_derivative_nonzero sup c _ _ _ m hm hAF haF hxa hRoot hS
end KenyonComplexUniformBase
#print axioms KenyonComplexUniformBase.complex_trans_base_simple
#print axioms KenyonComplexUniformBase.joint_trans_coeff_stable
#print axioms KenyonComplexUniformBase.uniform_complex_simple_from_trans

namespace KenyonJointParity
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Symmetric R118Simple KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonAllRealChamber KenyonEvenBase KenyonEvenTransport KenyonEvenDerivative KenyonEvenLeading KenyonParityChambers KenyonMarginChamber KenyonComplexCompact KenyonComplexSquarefree KenyonComplexEmbedding KenyonComplexTransport KenyonComplexUniformBase
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
def JointChamber (c:Coords K F)(d l:Nat):Prop:=
 ∃r:Nat→K,∃t:K,
  pre r (d+1)=1∧(∀i,d+1≤i→r i=0)∧(∀i,i<d+1→0<r i)∧0<t∧t<1∧(∀i,i<d+1→t<1-r i)∧
  exactDegree (FPoly r r (d+1) t) d∧AllComplexSimple c (FPoly r r (d+1) t) d∧
  ∃s:V (K:=K) l,SourceRealRoots (FPoly r r (d+1) t) d s
theorem joint_even_base (sup:SupExists (K:=K))(c:Coords K F)(m:Nat)(hm:2≤m)(he:m%2=0):
 JointChamber c (m-1) 1:=by
 have hcast:=uniform_cast (K:=K) m hm
 let a:K:=(m:K)⁻¹
 have ha:0<a:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hA:(m:K)*a=1:=Field.mul_inv_cancel (by grind)
 obtain ⟨t,ht,hTb,hTne,_,hComp,r,hr,hr1⟩:=joint_trans_coeff_stable sup c a ha m hm he
 let z:=r 0
 let x:=a*z/(z-1)
 let R:=uniformSpoke a m
 have hB:t<1-a:=by grind
 have hT1:t<1:=by grind
 have hSum:pre R m=1:=by unfold R;rw[uniform_sum,hA]
 have hTail:∀i,m≤i→R i=0:=by intro i hi;unfold R uniformSpoke;rw[if_neg (by omega)]
 have hPos:∀i,i<m→0<R i:=by intro i hi;unfold R uniformSpoke;rw[if_pos hi];exact ha
 have hT:∀i,i<m→t<1-R i:=by intro i hi;unfold R uniformSpoke;rw[if_pos hi];exact hB
 have hDeg:exactDegree (FPoly R R m t) (m-1):=by
   refine ⟨FPoly_degree_bound R R m t (by omega) hSum hSum,?_⟩
   unfold R
   rw[uniform_leading sup a t m hm hA ha]
   grind
 have hRoots:∀y,evalPoly (transPoly a t m) (m-1) y=0↔y=z:=by
   intro y;rw[hr.2.1 y]
   constructor
   · rintro ⟨i,hi⟩
     have h:i=0:=by omega
     rw[h] at hi
     exact hi
   · intro hy;exact ⟨0,hy⟩
 have hFRoot:∀y,evalPoly (FPoly R R m t) (m-1) y=0↔y=x:=uniform_root_transfer a t m (by omega) hA (by grind) (by grind) z hr1 hRoots
 have hInv:=inv_mobius a z (by grind) hr1
 have hDeriv:derivEval (FPoly R R m t) (m-1) x≠0:=by
   apply mobius_derivative_nonzero sup a t x m hm hA (by grind) hInv.1
   · change evalPoly (transPoly a t m) (m-1) ((a*z/(z-1))/(a*z/(z-1)-a))=0
     rw[hInv.2];exact (hRoots z).mpr rfl
   · change derivEval (transPoly a t m) (m-1) ((a*z/(z-1))/(a*z/(z-1)-a))≠0
     rw[hInv.2];exact hr.2.2 0
 have hR:SourceRealRoots (FPoly R R m t) (m-1) (fun _:Fin 1=>x):=by
   refine ⟨?_,?_,?_⟩
   · intro i j _;omega
   · intro y;rw[hFRoot y]
     constructor
     · intro h;exact ⟨0,h⟩
     · rintro ⟨i,h⟩;exact h
   · intro i;exact hDeriv
 have hS:AllComplexSimple c (FPoly R R m t) (m-1):=uniform_complex_simple_from_trans sup c a t m hm hA ha (by grind) hComp
 unfold JointChamber
 have hm1:m-1+1=m:=by omega
 rw[hm1]
 exact ⟨R,t,hSum,hTail,hPos,ht,hT1,hT,hDeg,hS,fun _=>x,hR⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem complex_shift_simple (c:Coords K F)(p:PolyCoeff K)(d:Nat)(hD:degreeBound p d)
 (hSimple:AllComplexSimple c p d)(h0:evalPoly p d 0≠0):
 AllComplexSimple c (shiftPoly p) (d+1):=by
 have hDeg:degreeBound (mapPoly c p) d:=by
   intro i hi;unfold mapPoly;rw[hD i hi,embed_zero]
 have hF0:evalPoly (mapPoly c p) d 0≠0:=by
   have he:=embed_eval c p d 0
   rw[embed_zero] at he
   rw[←he]
   exact embed_nonzero c _ h0
 intro z hz
 rw[embed_shift,eval_shift] at hz
 rw[embed_shift,deriv_shift _ _ _ hDeg]
 by_cases hz0:z=0
 · rw[hz0];grind
 · have hzP:evalPoly (mapPoly c p) d z=0:=by grind
   have hD:=hSimple z hzP
   grind
theorem joint_step (sup:SupExists (K:=K))(c:Coords K F)(d l:Nat)(h:JointChamber c d l):
 JointChamber c (d+1) (l+1):=by
 obtain ⟨r,t,hSum,hTail,hPos,ht,ht1,hT,hD,hSimple,s,hs⟩:=h
 have hShift:=equal_append_FPoly r (d+1) (hTail _ (by omega)) t
 have hLead:FPoly r r (d+2) t (d+1)≠0:=by rw[hShift];exact hD.2
 have hAt0:=no_zero_equal r d t hSum hPos ht
 have hRootNew:SourceRealRoots (FPoly r r (d+2) t) (d+1) (Fin.lastCases 0 s):=by
   rw[hShift];exact root_list_append_zero _ _ hD.1 s hs hAt0
 have hSimpleNew:AllComplexSimple c (FPoly r r (d+2) t) (d+1):=by
   rw[hShift];exact complex_shift_simple c _ _ hD.1 hSimple hAt0
 obtain ⟨es,hes,he⟩:=positive_null_from_sup sup
 let a:Nat→Nat→K:=fun k=>spokePerturb r (d+1) (es k)
 have hC:∀i,Conv (fun k=>a k i) (r i):=spoke_convergence r (d+1) (hTail _ (by omega)) es he
 obtain ⟨N,hN⟩:=exact_marginal_real_count_stable sup a a r r (fun _=>t) t (d+2) (d+1) hC hC (conv_const t) hLead (Fin.lastCases 0 s) hRootNew
 have hCoeff:=conv_FPoly a a r r (fun _=>t) t (d+2) hC hC (conv_const t)
 obtain ⟨M,hM⟩:=complex_simple_stable_real_coeff sup c (d+1) (fun k=>FPoly (a k) (a k) (d+2) t) (FPoly r r (d+2) t) (fun i _=>hCoeff i) hLead hSimpleNew
 obtain ⟨J,hJ⟩:=eventually_nonzero _ _ hLead (hCoeff (d+1))
 obtain ⟨L,hL⟩:=he ((1-t)/2) (by grind)
 let k:=max N (max M (max J L))
 have hkN:N≤k:=by unfold k;omega
 have hkM:M≤k:=by unfold k;omega
 have hkJ:J≤k:=by unfold k;omega
 have hkL:L≤k:=by unfold k;omega
 have hepos:=hes k
 have heup:=hL k hkL
 unfold Bound at heup
 have heSmall:es k<1-t:=by grind
 have heOne:es k<1:=by grind
 have hNorm:=spoke_normalized r (d+1) hSum (es k)
 refine ⟨a k,t,hNorm,?_,?_,ht,ht1,?_,⟨?_,hJ k hkJ⟩,hM k hkM,hN k hkN⟩
 · intro i hi
   unfold a spokePerturb;rw[if_neg (by omega),hTail _ (by omega)];grind
 · intro i hi
   by_cases heq:i=d+1
   · subst i;change 0<spokePerturb r (d+1) (es k) (d+1);simpa [spokePerturb] using hepos
   · have hp:=hPos i (by omega)
     unfold a spokePerturb;rw[if_neg heq]
     exact OrderedRing.mul_pos (by grind) hp
 · intro i hi
   by_cases heq:i=d+1
   · subst i;change t<1-spokePerturb r (d+1) (es k) (d+1);simp [spokePerturb];grind
   · have hp:=hPos i (by omega)
     have hpT:=hT i (by omega)
     have hm:0≤es k*r i:=OrderedRing.mul_nonneg (Std.le_of_lt hepos) (Std.le_of_lt hp)
     unfold a spokePerturb;rw[if_neg heq];grind
 · have hb:=FPoly_degree_bound (a k) (a k) (d+2) t (by omega) hNorm hNorm
   simpa using hb
theorem joint_steps (sup:SupExists (K:=K))(c:Coords K F)(d l:Nat)(h:JointChamber c d l)(k:Nat):
 JointChamber c (d+k) (l+k):=by
 induction k with
 |zero=>simpa using h
 |succ k ih=>exact joint_step sup c _ _ ih
theorem full_joint_parity (sup:SupExists (K:=K))(c:Coords K F)(m s:Nat)(hm:2*s+2≤m):
 JointChamber c (m-1) (m-1-2*s):=by
 let j:=2*s+2
 have hJ:j≤m:=hm
 have hbase:=joint_even_base sup c j (by unfold j;omega) (by unfold j;omega)
 have h:=joint_steps sup c (j-1) 1 hbase (m-j)
 have hd:j-1+(m-j)=m-1:=by unfold j at *;omega
 have hl:1+(m-j)=m-1-2*s:=by unfold j at *;omega
 rw[hd,hl] at h
 exact h
end KenyonJointParity
#print axioms KenyonJointParity.joint_even_base
#print axioms KenyonJointParity.joint_step
#print axioms KenyonJointParity.full_joint_parity

