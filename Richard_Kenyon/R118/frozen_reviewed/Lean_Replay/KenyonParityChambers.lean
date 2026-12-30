import KenyonAllRealChamber
namespace KenyonEvenBase
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Symmetric R118SymmetricInverse R118Simple KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def transPoly (a T:K)(m:Nat):PolyCoeff K:=fun i=>if i<m then T-a*(i:K) else 0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trans_base (a:K)(m:Nat)(h2:(2:K)≠0):transPoly a (a*((m:K)-1)/2) m=fun i=>(-a/2)*gPoly m i:=by
 funext i;unfold transPoly gPoly;split
 · grind
 · grind
theorem uniform_cast (m:Nat)(hm:2≤m):1<(m:K):=by
 have h:=nat_le (K:=K) (show 2≤m from hm)
 have h2:((2:Nat):K)=2:=by rw[Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_zero];grind
 rw[h2] at h;grind
theorem trans_even_at_base (a:K)(ha:0<a)(m:Nat)(hm:2≤m)(he:m%2=0):
 SourceRealRoots (transPoly a (a*((m:K)-1)/2) m) (m-1) (fun _:Fin 1=>1):=by
 have hcast:=uniform_cast (K:=K) m hm
 rw[trans_base a m (by grind)]
 refine ⟨?_,?_,?_⟩
 · intro i j _;omega
 · intro z;rw[eval_scale,eval_g_poly m (by omega)]
   have h:(-a/2)*symG m z=0↔symG m z=0:=by grind
   rw[h,all_real_roots_exact m hm z]
   constructor
   · rintro (h|h)
     · exact ⟨0,h⟩
     · omega
   · rintro ⟨i,rfl⟩;exact Or.inl rfl
 · intro i;rw[deriv_eval_scale,←symGD_is_derivEval m hm]
   have h:=g_all_roots_simple m hm (by grind) (by grind) (by grind) (by grind) (1:K) (symG_one m)
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trans_degree (a T:K)(m:Nat)(hm:0<m):degreeBound (transPoly a T m) (m-1):=by
 intro i hi;unfold transPoly;rw[if_neg (by omega)]
theorem trans_eval_one (a T:K)(m:Nat)(hm:0<m):
 evalPoly (transPoly a T m) (m-1) 1=(m:K)*(T-a*((m:K)-1)/2):=by
 have hi:m-1+1=m:=by omega
 unfold evalPoly
 rw[hi,prefix_agree (fun i=>transPoly a T m i*(1:K)^i) (fun i=>T-a*(i:K)) m]
 · rw[prefix_sub,prefix_scale,arith_pre m (by grind)]
   have ht:pre (fun _:Nat=>T) m=(m:K)*T:=by
     clear hm hi
     induction m with
     |zero=>change 0=((0:Nat):K)*T;rw[Semiring.natCast_zero];grind
     |succ m ih=>rw[prefix_succ,ih,Semiring.natCast_succ];grind
   rw[ht];grind
 · intro i hi;unfold transPoly;rw[if_pos hi]
   have h:(1:K)^i=1:=by clear hi;induction i with |zero=>rw[Semiring.pow_zero] |succ i ih=>rw[Semiring.pow_succ,ih];grind
   rw[h];grind
theorem trans_coeff_stable (sup:SupExists (K:=K))(a:K)(ha:0<a)(m:Nat)(hm:2≤m)(he:m%2=0):
 ∃T:K,0<T∧T<a*((m:K)-1)∧T≠a*((m:K)-1)/2∧
  exactDegree (transPoly a T m) (m-1)∧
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
 let e:K:=if δ≤t0 then δ/2 else t0/2
 have hePos:0<e:=by unfold e;split <;> grind
 have heLt:e<t0:=by unfold e;split <;> grind
 have heD:e≤δ:=by unfold e;split <;> grind
 let T:=t0-e
 have hTp:0<T:=by unfold T;grind
 have hTb:T<a*((m:K)-1):=by unfold T t0;grind
 have hTne:T≠a*((m:K)-1)/2:=by unfold T t0;grind
 have hClose:∀i,i≤m-1→Bound δ (transPoly a T m i-transPoly a t0 m i):=by
   intro i hi;unfold transPoly;rw[if_pos (by omega)];unfold T Bound;grind
 obtain ⟨r,hr⟩:=hNear (transPoly a T m) hClose
 refine ⟨T,hTp,hTb,hTne,⟨trans_degree a T m (by omega),?_⟩,r,hr,?_⟩
 · unfold transPoly;rw[if_pos (by omega),hcastm];grind
 · intro hz
   have hR:evalPoly (transPoly a T m) (m-1) 1=0:=hr.2.1 1 |>.mpr ⟨0,hz.symm⟩
   rw[trans_eval_one a T m (by omega)] at hR
   grind
end KenyonEvenBase
#print axioms KenyonEvenBase.trans_coeff_stable

namespace KenyonEvenTransport
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Symmetric R118SymmetricInverse R118Simple KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenBase
variable {K:Type} [Field K]
local instance:NatCast K:=Semiring.natCast
def uniformSpoke (a:K)(m:Nat):Nat→K:=fun i=>if i<m then a else 0
theorem prefix_const (a:K)(m:Nat):pre (fun _=>a) m=(m:K)*a:=by
 induction m with
 |zero=>change 0=((0:Nat):K)*a;rw[Semiring.natCast_zero];grind
 |succ m ih=>rw[prefix_succ,ih,Semiring.natCast_succ];grind
theorem uniform_sum (a:K)(m:Nat):pre (uniformSpoke a m) m=(m:K)*a:=by
 rw[prefix_agree _ (fun _=>a) m, prefix_const]
 intro i hi;unfold uniformSpoke;rw[if_pos hi]
theorem uniform_Pval (a:K)(m:Nat)(x:K):Pval (uniformSpoke a m) (uniformSpoke a m) m x=x^m:=by
 have h:∀(r:Nat→K)(n:Nat),Pval r r n x=x^n:=by
   intro r n;induction n with
   |zero=>change 1=x^0;rw[Semiring.pow_zero]
   |succ n ih=>change Pval r r n x*(x-delta r r (n+1))=x^(n+1);rw[ih,equal_delta,Semiring.pow_succ];grind
 exact h _ _
theorem uniform_Qval (a:K)(m:Nat)(x:K):Qval (uniformSpoke a m) (uniformSpoke a m) m x=(x-a)^m:=by
 have h:∀n:Nat,n≤m→Qval (uniformSpoke a m) (uniformSpoke a m) n x=(x-a)^n:=by
   intro n;induction n with
   |zero=>intro _;change 1=(x-a)^0;rw[Semiring.pow_zero]
   |succ n ih=>
     intro hn
     change Qval (uniformSpoke a m) (uniformSpoke a m) n x*(x-delta (uniformSpoke a m) (uniformSpoke a m) n-uniformSpoke a m n)=(x-a)^(n+1)
     rw[ih (by omega),equal_delta,Semiring.pow_succ];unfold uniformSpoke;rw[if_pos (by omega)];grind
 exact h m (by omega)
theorem trans_telescope (a T z:K)(m:Nat):
 (z-1)*pre (fun i:Nat=>(T-a*(i:K))*z^i) m=(T-a*(m:K))*z^m+a*z*geom m z-T:=by
 induction m with
 |zero=>change (z-1)*0=(T-a*((0:Nat):K))*z^0+a*z*0-T;rw[Semiring.natCast_zero,Semiring.pow_zero];grind
 |succ m ih=>rw[prefix_succ,Semiring.natCast_succ,Semiring.pow_succ,geom_succ]
             grind
theorem trans_factor (a T z:K)(m:Nat)(hm:0<m)(hA:(m:K)*a=1):
 (z-1)*evalPoly (transPoly a T m) (m-1) z=T*(z^m-1)+a*z*geom m z-z^m:=by
 unfold evalPoly
 have hi:m-1+1=m:=by omega
 rw[hi,prefix_agree _ (fun i=> (T-a*(i:K))*z^i) m]
 · have h:=trans_telescope a T z m;grind
 · intro i hi;unfold transPoly;rw[if_pos hi]
theorem pow_product (x y:K)(m:Nat):(x*y)^m=x^m*y^m:=by
 induction m with
 |zero=>rw[Semiring.pow_zero,Semiring.pow_zero,Semiring.pow_zero];grind
 |succ m ih=>rw[Semiring.pow_succ,ih,Semiring.pow_succ,Semiring.pow_succ];grind
theorem uniform_eval (a T x:K)(m:Nat)(hm:0<m)(hA:(m:K)*a=1):
 evalPoly (FPoly (uniformSpoke a m) (uniformSpoke a m) m T) (m-1) x=(T+x)*(x^m-(x-a)^m)-x^m:=by
 have h:=uniform_sum a m
 rw[hA] at h
 rw[FPoly_eval _ _ _ _ _ hm h h,uniform_Pval,uniform_Qval]
theorem eval_mobius (a T x:K)(m:Nat)(hm:0<m)(hA:(m:K)*a=1)(ha:a≠0)(hx:x≠a):
 evalPoly (FPoly (uniformSpoke a m) (uniformSpoke a m) m T) (m-1) x=
 a*(x-a)^(m-1)*evalPoly (transPoly a T m) (m-1) (x/(x-a)):=by
 let h:=x-a
 let z:=x/h
 have hh:h≠0:=by unfold h;grind
 have hzx:z*h=x:=by unfold z;grind
 have hz1:(z-1)*h=a:=by unfold h at hzx ⊢;grind
 have hpower:x^m=z^m*h^m:=by rw[←pow_product,hzx]
 have hGeo:=geom_telescopes m z
 have hXZ:x*(z-1)=a*z:=by grind
 have htrans:=trans_factor a T z m hm hA
 have h1:(T+x)*(z^m-1)-z^m=(z-1)*evalPoly (transPoly a T m) (m-1) z:=by
   have h2:x*(z^m-1)=a*z*geom m z:=by
     have he:z^m-1=(z-1)*geom m z:=by grind
     rw[he];grind
   grind
 have hm1:m=(m-1)+1:=by omega
 have hpow:h^m=h^(m-1)*h:=by conv => lhs;rw[hm1];rw[Semiring.pow_succ]
 rw[uniform_eval a T x m hm hA]
 change (T+x)*(x^m-h^m)-x^m=a*h^(m-1)*evalPoly (transPoly a T m) (m-1) z
 rw[hpower]
 calc _=h^m*((T+x)*(z^m-1)-z^m):=by grind
      _=h^m*((z-1)*evalPoly (transPoly a T m) (m-1) z):=by rw[h1]
      _=_:=by rw[hpow];grind
theorem pow_nonzero (x:K)(hx:x≠0)(m:Nat):x^m≠0:=by
 induction m with
 |zero=>rw[Semiring.pow_zero];grind
 |succ m ih=>rw[Semiring.pow_succ];grind
theorem mobius_invol (a x:K)(ha:a≠0)(hx:x≠a):
 x/(x-a)≠1∧a*(x/(x-a))/(x/(x-a)-1)=x:=by
 have h:x-a≠0:=by grind
 have h1:(x/(x-a))*(x-a)=x:=by grind
 have h2:(x/(x-a)-1)*(x-a)=a:=by grind
 have h3:x/(x-a)-1≠0:=by grind
 refine ⟨by grind,?_⟩
 grind
theorem inv_mobius (a z:K)(ha:a≠0)(hz:z≠1):
 a*z/(z-1)≠a∧(a*z/(z-1))/(a*z/(z-1)-a)=z:=by
 have h:z-1≠0:=by grind
 have h1:(a*z/(z-1))*(z-1)=a*z:=by grind
 have h2:(a*z/(z-1)-a)*(z-1)=a:=by grind
 have h3:a*z/(z-1)-a≠0:=by grind
 exact ⟨by grind,by grind⟩
theorem uniform_root_transfer (a T:K)(m:Nat)(hm:0<m)(hA:(m:K)*a=1)(ha:a≠0)(hT:T+a≠1)
 (z:K)(hz:z≠1)(hRoots:∀x,evalPoly (transPoly a T m) (m-1) x=0↔x=z):
 ∀x,evalPoly (FPoly (uniformSpoke a m) (uniformSpoke a m) m T) (m-1) x=0↔x=a*z/(z-1):=by
 intro x
 have hInv:=inv_mobius a z ha hz
 constructor
 · intro h
   have hx:x≠a:=by
     intro hxa;subst x
     rw[uniform_eval a T a m hm hA] at h
     have hz:(a-a)^m=0:=by
       have h0:a-a=0:=by grind
       rw[h0]
       cases m with
       |zero=>omega
       |succ m=>rw[Semiring.pow_succ];grind
     rw[hz] at h
     have hp:=pow_nonzero a ha m
     grind
   rw[eval_mobius a T x m hm hA ha hx] at h
   have hp:=pow_nonzero (x-a) (by grind) (m-1)
   have hh:evalPoly (transPoly a T m) (m-1) (x/(x-a))=0:=by grind
   have hz':x/(x-a)=z:=(hRoots _).mp hh
   have h2:=(mobius_invol a x ha hx).2
   rw[hz'] at h2
   exact h2.symm
 · intro hx;subst x
   rw[eval_mobius a T _ m hm hA ha hInv.1,hInv.2,(hRoots _).mpr rfl]
   grind
end KenyonEvenTransport
#print axioms KenyonEvenTransport.uniform_root_transfer

namespace KenyonEvenDerivative
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Symmetric R118SymmetricInverse R118Simple KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenBase KenyonEvenTransport
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem inv_neg_all (x:K):(-x)⁻¹= -(x⁻¹):=by
 by_cases hx:x=0
 · subst x;grind
 · have h1:x*x⁻¹=1:=Field.mul_inv_cancel hx
   have h2:(-x)*(-x)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
theorem conv_inv_nonzero (f:Nat→K)(x:K)(hx:x≠0)(h:Conv f x):Conv (fun k=>(f k)⁻¹) x⁻¹:=by
 by_cases hpos:0<x
 · exact conv_inv_positive f x hpos h
 · have hn:0< -x:=by grind
   have hc:=conv_inv_positive _ _ hn (conv_neg _ _ h)
   have hcn:=conv_neg _ _ hc
   have hf:(fun k=> -((-f k)⁻¹))=(fun k=>(f k)⁻¹):=by funext k;rw[inv_neg_all];grind
   have he: -((-x)⁻¹)=x⁻¹:=by rw[inv_neg_all];grind
   rw[hf,he] at hcn
   exact hcn
theorem mobius_derivative_nonzero (sup:SupExists (K:=K))(a T x:K)(m:Nat)(hm:2≤m)(hA:(m:K)*a=1)(ha:a≠0)(hx:x≠a)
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
 let xs:Nat→K:=if a<x then fun k=>x+eps k else fun k=>x-eps k
 have hxs:Conv xs x:=by
   unfold xs
   split
   · have h:=conv_add _ _ _ _ (conv_const x) he
     have hh:x+0=x:=by grind
     rw[hh] at h;exact h
   · have h:=conv_sub _ _ _ _ (conv_const x) he
     have hh:x-0=x:=by grind
     rw[hh] at h;exact h
 have hxa:∀k,xs k≠a:=by
   intro k;unfold xs
   have hh:=hes k
   split <;> grind
 have hxx:∀k,xs k≠x:=by
   intro k;unfold xs
   have hh:=hes k
   split <;> grind
 let zs:Nat→K:=fun k=>xs k/(xs k-a)
 have hzd:Conv (fun k=>xs k-a) (x-a):=conv_sub _ _ _ _ hxs (conv_const a)
 have hzs:Conv zs z:=by
   have hh:=conv_mul _ _ _ _ hxs (conv_inv_nonzero _ _ (by grind) hzd)
   have hf:(fun i=>xs i*(xs i-a)⁻¹)=zs:=by funext i;unfold zs;grind
   have hz:x*(x-a)⁻¹=z:=by unfold z;grind
   rw[hf,hz] at hh;exact hh
 let Dp:=fun k=>diffP d (sliceCoeff p d) (xs k) x
 let Dq:=fun k=>diffP d (sliceCoeff q d) (zs k) z
 have hDp:Conv Dp (diffP d (sliceCoeff p d) x x):=
   conv_diffP d _ _ xs (fun _=>x) x x (fun i=>conv_const _) hxs (conv_const x)
 have hDq:Conv Dq (diffP d (sliceCoeff q d) z z):=
   conv_diffP d _ _ zs (fun _=>z) z z (fun i=>conv_const _) hzs (conv_const z)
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
 have hA1:=conv_mul _ _ _ _ (conv_mul _ _ _ _ hzd (conv_const (x-a))) hDp
 have hA2:=conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_const (-a*a)) (conv_pow _ _ hzd d)) hDq
 have heqF:(fun k=>(xs k-a)*(x-a)*Dp k)=(fun k=> -a*a*(xs k-a)^d*Dq k):=funext heq
 rw[heqF] at hA1
 have heqL:=conv_unique _ _ _ hA1 hA2
 change derivEval p d x≠0
 intro hzero
 rw[hzero] at heqL
 have hn:=pow_nonzero (x-a) (by grind) d
 change derivEval q d z≠0 at hSimple
 grind
end KenyonEvenDerivative
#print axioms KenyonEvenDerivative.mobius_derivative_nonzero

namespace KenyonEvenLeading
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Symmetric R118SymmetricInverse R118Simple KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonEvenBase KenyonEvenTransport KenyonEvenDerivative
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem uniform_leading (sup:SupExists (K:=K))(a T:K)(m:Nat)(hm:2≤m)(hA:(m:K)*a=1)(ha:0<a):
 FPoly (uniformSpoke a m) (uniformSpoke a m) m T (m-1)=T-a*((m:K)-1)/2:=by
 let d:=m-1
 let p:=FPoly (uniformSpoke a m) (uniformSpoke a m) m T
 let q:=transPoly a T m
 obtain ⟨eps,hes,he⟩:=positive_null_from_sup sup
 have heps:0<1/(2*a):=by
   have hp:0<(2:K)*a:=OrderedRing.mul_pos (by grind) ha
   have hi:=Field.IsOrdered.inv_pos_iff.mpr hp
   grind
 obtain ⟨N,hN⟩:=he (1/(2*a)) heps
 let es:Nat→K:=fun k=>eps (k+N)
 have hes0:∀k,0<es k:=fun k=>hes (k+N)
 have hesC:Conv es 0:=conv_reindex_ge _ _ he _ (fun k=>by omega)
 have hBound:∀k,a*es k≤1/2:=by
   intro k
   have h:=hN (k+N) (by omega)
   change Bound (1/(2*a)) (es k-0) at h
   unfold Bound at h
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_left (show es k≤1/(2*a) by grind) (Std.le_of_lt ha)
   grind
 let xs:Nat→K:=fun k=>(es k)⁻¹
 let bs:Nat→K:=fun k=>1-a*es k
 let zs:Nat→K:=fun k=>(bs k)⁻¹
 have hbs:∀k,0<bs k:=by intro k;unfold bs;have h:=hBound k;grind
 have hbsC:Conv bs 1:=by
   have h:=conv_sub _ _ _ _ (conv_const (1:K)) (conv_mul _ _ _ _ (conv_const a) hesC)
   have hh:(1:K)-a*0=1:=by grind
   rw[hh] at h;exact h
 have hzsC:Conv zs 1:=by
   have hh:=conv_inv_positive bs 1 (by grind) hbsC
   have h1:(1:K)⁻¹=1:=by grind
   rw[h1] at hh;exact hh
 have hEq:∀k,revP d (sliceCoeff p d) (es k)=a*(bs k)^d*evalP d (sliceCoeff q d) (zs k):=by
   intro k
   have he0:es k≠0:=by have h:=hes0 k;grind
   have hx:xs k≠0:=by unfold xs;grind
   have hxe:xs k*es k=1:=by unfold xs;grind
   have hxInv:(xs k)⁻¹=es k:=by grind
   have hxb:(xs k-a)*es k=bs k:=by unfold bs;grind
   have hb0:bs k≠0:=by have h:=hbs k;grind
   have hxa:xs k≠a:=by intro h;rw[h] at hxb;grind
   have hzs:xs k/(xs k-a)=zs k:=by unfold zs;grind
   have hr:=reverse_identity d (sliceCoeff p d) (xs k) hx
   rw[hxInv,source_eval_horner] at hr
   rw[←hr]
   have hmobi:evalPoly p d (xs k)=a*(xs k-a)^d*evalPoly q d (xs k/(xs k-a)):=
      eval_mobius a T (xs k) m (by omega) hA (by grind) hxa
   rw[hmobi,hzs,source_eval_horner,←hxb,pow_product]
   grind
 have hL:=conv_revP d (fun _=>sliceCoeff p d) (sliceCoeff p d) es 0 (fun i=>conv_const _) hesC
 have hR:=conv_mul _ _ _ _ (conv_mul _ _ _ _ (conv_const a) (conv_pow _ _ hbsC d))
    (conv_evalP d (fun _=>sliceCoeff q d) (sliceCoeff q d) zs 1 (fun i=>conv_const _) hzsC)
 have hf:(fun k=>revP d (sliceCoeff p d) (es k))=(fun k=>a*(bs k)^d*evalP d (sliceCoeff q d) (zs k)):=funext hEq
 rw[hf] at hL
 have hLim:=conv_unique _ _ _ hL hR
 rw[reverse_at_zero,source_eval_horner] at hLim
 have h1:(1:K)^d=1:=by induction d with |zero=>rw[Semiring.pow_zero] |succ d ih=>rw[Semiring.pow_succ,ih];grind
 rw[h1] at hLim
 change p d=a*1*evalPoly q d 1 at hLim
 unfold q d at hLim
 rw[trans_eval_one a T m (by omega)] at hLim
 unfold p d at *
 grind
end KenyonEvenLeading
#print axioms KenyonEvenLeading.uniform_leading

namespace KenyonParityChambers
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Symmetric R118SymmetricInverse R118Simple KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonAllRealChamber KenyonEvenBase KenyonEvenTransport KenyonEvenDerivative KenyonEvenLeading
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def Chamber (d l:Nat):Prop:=
 ∃r:Nat→K,∃t:K,
  pre r (d+1)=1∧(∀i,d+1≤i→r i=0)∧(∀i,i<d+1→0<r i)∧0<t∧t<1∧(∀i,i<d+1→t<1-r i)∧
  exactDegree (FPoly r r (d+1) t) d∧∃s:V (K:=K) l,SourceRealRoots (FPoly r r (d+1) t) d s
theorem uniform_even_chamber (sup:SupExists (K:=K))(m:Nat)(hm:2≤m)(he:m%2=0):Chamber (K:=K) (m-1) 1:=by
 have hcast:=uniform_cast (K:=K) m hm
 let a:K:=(m:K)⁻¹
 have ha:0<a:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hA:(m:K)*a=1:=Field.mul_inv_cancel (by grind)
 obtain ⟨t,ht,hTb,hTne,_,r,hr,hr1⟩:=trans_coeff_stable sup a ha m hm he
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
 unfold Chamber
 have hm1:m-1+1=m:=by omega
 rw[hm1]
 exact ⟨R,t,hSum,hTail,hPos,ht,hT1,hT,hDeg,fun _=>x,hR⟩
theorem chamber_step (sup:SupExists (K:=K))(d l:Nat)(h:Chamber (K:=K) d l):Chamber (K:=K) (d+1) (l+1):=by
 obtain ⟨r,t,hSum,hTail,hPos,ht,ht1,hT,hDeg,s,hs⟩:=h
 obtain ⟨e,he,he1,hN,hP,hTN,hDN,w,hw⟩:=one_step_spoke_real_count sup r d t hSum (hTail _ (by omega)) hPos ht ht1 hT hDeg.2 s hs
   (no_zero_equal r d t hSum hPos ht)
 refine ⟨spokePerturb r (d+1) e,t,hN,?_,hP,ht,ht1,hTN,hDN,w,hw⟩
 intro i hi;unfold spokePerturb;rw[if_neg (by omega),hTail i (by omega)];grind
theorem chamber_steps (sup:SupExists (K:=K))(d l:Nat)(h:Chamber (K:=K) d l)(k:Nat):Chamber (K:=K) (d+k) (l+k):=by
 induction k with
 |zero=>simpa using h
 |succ k ih=>exact chamber_step sup _ _ ih
theorem full_parity_real_root_spectrum (sup:SupExists (K:=K))(m s:Nat)(hm:2*s+2≤m):
 Chamber (K:=K) (m-1) (m-1-2*s):=by
 let j:=2*s+2
 have hJ:j≤m:=hm
 have hbase:=uniform_even_chamber sup j (by unfold j;omega) (by unfold j;omega)
 have h:=chamber_steps sup (j-1) 1 hbase (m-j)
 have hd:j-1+(m-j)=m-1:=by unfold j at *;omega
 have hl:1+(m-j)=m-1-2*s:=by unfold j at *;omega
 rw[hd,hl] at h
 exact h
end KenyonParityChambers
#print axioms KenyonParityChambers.uniform_even_chamber
#print axioms KenyonParityChambers.full_parity_real_root_spectrum

