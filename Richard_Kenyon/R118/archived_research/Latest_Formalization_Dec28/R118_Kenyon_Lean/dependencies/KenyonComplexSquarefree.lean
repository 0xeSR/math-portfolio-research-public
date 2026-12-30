import KenyonAllRealChamber
namespace KenyonComplexCompact
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonPolynomialBridge
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
structure Coords (K F:Type) [Field K] [Field F] where
 re:F→K
 im:F→K
 ofParts:K→K→F
 re_mk:∀a b,re (ofParts a b)=a
 im_mk:∀a b,im (ofParts a b)=b
 decompose:∀z,ofParts (re z) (im z)=z
 zero_re:re 0=0
 zero_im:im 0=0
 one_re:re 1=1
 one_im:im 1=0
 add_re:∀x y,re (x+y)=re x+re y
 add_im:∀x y,im (x+y)=im x+im y
 mul_re:∀x y,re (x*y)=re x*re y-im x*im y
 mul_im:∀x y,im (x*y)=re x*im y+im x*re y
def CConv (c:Coords K F)(f:Nat→F)(a:F):Prop:=
 Conv (fun k=>c.re (f k)) (c.re a)∧Conv (fun k=>c.im (f k)) (c.im a)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coord_ext (c:Coords K F)(x y:F)(hr:c.re x=c.re y)(hi:c.im x=c.im y):x=y:=by
 rw[←c.decompose x,←c.decompose y,hr,hi]
theorem cconv_const (c:Coords K F)(a:F):CConv c (fun _=>a) a:=⟨conv_const _,conv_const _⟩
theorem cconv_add (c:Coords K F)(f g:Nat→F)(a b:F)(hf:CConv c f a)(hg:CConv c g b):
 CConv c (fun k=>f k+g k) (a+b):=by
 refine ⟨?_,?_⟩
 · have h:=conv_add _ _ _ _ hf.1 hg.1
   simpa only[c.add_re] using h
 · have h:=conv_add _ _ _ _ hf.2 hg.2
   simpa only[c.add_im] using h
theorem cconv_mul (c:Coords K F)(f g:Nat→F)(a b:F)(hf:CConv c f a)(hg:CConv c g b):
 CConv c (fun k=>f k*g k) (a*b):=by
 refine ⟨?_,?_⟩
 · have h:=conv_sub _ _ _ _ (conv_mul _ _ _ _ hf.1 hg.1) (conv_mul _ _ _ _ hf.2 hg.2)
   simpa only[c.mul_re] using h
 · have h:=conv_add _ _ _ _ (conv_mul _ _ _ _ hf.1 hg.2) (conv_mul _ _ _ _ hf.2 hg.1)
   simpa only[c.mul_im] using h
theorem cconv_pow (c:Coords K F)(f:Nat→F)(a:F)(h:CConv c f a)(n:Nat):
 CConv c (fun k=>f k^n) (a^n):=by
 induction n with
 |zero=>simp only[Semiring.pow_zero];exact cconv_const c 1
 |succ n ih=>simp only[Semiring.pow_succ];exact cconv_mul c _ _ _ _ ih h
theorem cconv_unique (c:Coords K F)(f:Nat→F)(a b:F)(ha:CConv c f a)(hb:CConv c f b):a=b:=
 coord_ext c a b (conv_unique _ _ _ ha.1 hb.1) (conv_unique _ _ _ ha.2 hb.2)
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cconv_reindex (c:Coords K F)(f:Nat→F)(a:F)(h:CConv c f a)(φ:Nat→Nat)(hφ:∀k,k≤φ k):
 CConv c (fun k=>f (φ k)) a:=
 ⟨conv_reindex_ge _ _ h.1 φ hφ,conv_reindex_ge _ _ h.2 φ hφ⟩
theorem cconv_eval (c:Coords K F)(n:Nat)(cs:Nat→V (K:=F) (n+1))(p:V (K:=F) (n+1))(xs:Nat→F)(x:F)
 (hC:∀i,CConv c (fun k=>cs k i) (p i))(hX:CConv c xs x):
 CConv c (fun k=>evalP n (cs k) (xs k)) (evalP n p x):=by
 induction n with
 |zero=>exact hC 0
 |succ n ih=>
   change CConv c (fun k=>cs k 0+xs k*evalP n (fun i=>cs k i.succ) (xs k)) (p 0+x*evalP n (fun i=>p i.succ) x)
   exact cconv_add c _ _ _ _ (hC 0) (cconv_mul c _ _ _ _ hX (ih _ _ (fun i=>hC i.succ)))
theorem cconv_diff (c:Coords K F)(n:Nat)(cs:Nat→V (K:=F) (n+1))(p:V (K:=F) (n+1))(xs ys:Nat→F)(x y:F)
 (hC:∀i,CConv c (fun k=>cs k i) (p i))(hX:CConv c xs x)(hY:CConv c ys y):
 CConv c (fun k=>diffP n (cs k) (xs k) (ys k)) (diffP n p x y):=by
 induction n with
 |zero=>exact cconv_const c 0
 |succ n ih=>
   change CConv c (fun k=>evalP n (fun i=>cs k i.succ) (xs k)+ys k*diffP n (fun i=>cs k i.succ) (xs k) (ys k))
      (evalP n (fun i=>p i.succ) x+y*diffP n (fun i=>p i.succ) x y)
   exact cconv_add c _ _ _ _ (cconv_eval c n _ _ xs x (fun i=>hC i.succ) hX)
      (cconv_mul c _ _ _ _ hY (ih _ _ (fun i=>hC i.succ)))
theorem cconv_rev (c:Coords K F)(n:Nat)(cs:Nat→V (K:=F) (n+1))(p:V (K:=F) (n+1))(xs:Nat→F)(x:F)
 (hC:∀i,CConv c (fun k=>cs k i) (p i))(hX:CConv c xs x):
 CConv c (fun k=>revP n (cs k) (xs k)) (revP n p x):=by
 induction n with
 |zero=>exact hC 0
 |succ n ih=>
   change CConv c (fun k=>revP n (fun i=>cs k i.succ) (xs k)+cs k 0*(xs k)^(n+1))
     (revP n (fun i=>p i.succ) x+p 0*x^(n+1))
   exact cconv_add c _ _ _ _ (ih _ _ (fun i=>hC i.succ))
     (cconv_mul c _ _ _ _ (hC 0) (cconv_pow c _ _ hX (n+1)))
def CBound (c:Coords K F)(B:K)(x:F):Prop:=Bound B (c.re x)∧Bound B (c.im x)
theorem sq_nonnegative (x:K):0≤x*x:=by
 by_cases hx:0≤x
 · exact OrderedRing.mul_nonneg hx hx
 · have hp:0≤ -x:=by grind
   have h:=OrderedRing.mul_nonneg hp hp;grind
theorem sq_pos (x:K)(hx:x≠0):0<x*x:=by
 by_cases hp:0<x
 · exact OrderedRing.mul_pos hp hp
 · have h:0< -x:=by grind
   have h1:=OrderedRing.mul_pos h h;grind
theorem coord_inv_sq (c:Coords K F)(x:F)(hx:x≠0):
 let N:=c.re x*c.re x+c.im x*c.im x
 0<N∧c.re x⁻¹*c.re x⁻¹*N+c.im x⁻¹*c.im x⁻¹*N=1:=by
 let a:=c.re x
 let b:=c.im x
 let u:=c.re x⁻¹
 let v:=c.im x⁻¹
 have hx1:a≠0∨b≠0:=by
   by_cases ha:a=0
   · right;intro hb;apply hx
     apply coord_ext c x 0
     · rw[c.zero_re];exact ha
     · rw[c.zero_im];exact hb
   · exact Or.inl ha
 have hN:0<a*a+b*b:=by
   rcases hx1 with ha|hb
   · have h1:=sq_pos a ha;have h2:=sq_nonnegative b;grind
   · have h1:=sq_pos b hb;have h2:=sq_nonnegative a;grind
 have hcan:x*x⁻¹=1:=Field.mul_inv_cancel hx
 have hr:=congrArg c.re hcan
 have hi:=congrArg c.im hcan
 rw[c.mul_re,c.one_re] at hr
 rw[c.mul_im,c.one_im] at hi
 change a*u-b*v=1 at hr
 change a*v+b*u=0 at hi
 have hr2:=congrArg (fun t=>t*t) hr
 have hi2:=congrArg (fun t=>t*t) hi
 exact ⟨hN,by grind⟩
end KenyonComplexCompact
#print axioms KenyonComplexCompact.coord_inv_sq

namespace KenyonComplexRoots
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonPolynomialBridge KenyonComplexCompact
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
theorem sq_outside (x B:K)(hB:0≤B)(h:¬Bound B x):B*B<x*x:=by
 by_cases hp:B<x
 · have h1:=OrderedRing.mul_pos (show 0<x-B by grind) (show 0<x+B by grind)
   grind
 · have hn:x< -B:=by
     by_cases hh:x< -B
     · exact hh
     · exfalso;apply h;unfold Bound;grind
   have h1:=OrderedRing.mul_pos (show 0< -x-B by grind) (show 0< -x+B by grind)
   grind
theorem c_inverse_outside (c:Coords K F)(x:F)(B eps:K)(he:0<eps)(hB:eps⁻¹≤B)
 (hOut:¬CBound c B x):CBound c eps x⁻¹:=by
 have heI:0<eps⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 have hb:0≤B:=by grind
 have hx:x≠0:=by
   intro hz;rw[hz] at hOut;apply hOut;unfold CBound Bound
   rw[c.zero_re,c.zero_im];grind
 let N:=c.re x*c.re x+c.im x*c.im x
 obtain ⟨hn,hSq⟩:=coord_inv_sq c x hx
 change 0<N at hn
 change c.re x⁻¹*c.re x⁻¹*N+c.im x⁻¹*c.im x⁻¹*N=1 at hSq
 have hN:B*B<N:=by
   by_cases hR:Bound B (c.re x)
   · have hI:¬Bound B (c.im x):=fun h=>hOut ⟨hR,h⟩
     have h1:=sq_outside _ _ hb hI
     have h2:=sq_nonnegative (c.re x)
     unfold N;grind
   · have h1:=sq_outside _ _ hb hR
     have h2:=sq_nonnegative (c.im x)
     unfold N;grind
 have hBB:eps⁻¹*eps⁻¹≤B*B:=by
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hB (Std.le_of_lt heI)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hB hb
   grind
 have heN:1<N*eps*eps:=by
   have h:=OrderedRing.mul_lt_mul_of_pos_right (show eps⁻¹*eps⁻¹<N by grind) he
   have h2:=OrderedRing.mul_lt_mul_of_pos_right h he
   have hcan:eps*eps⁻¹=1:=Field.mul_inv_cancel (by grind)
   have heq:eps⁻¹*eps⁻¹*eps*eps=1:=by calc
     _=(eps*eps⁻¹)*(eps*eps⁻¹):=by grind
     _=1:=by rw[hcan];grind
   rw[heq] at h2
   exact h2
 have hR:¬Bound eps (c.re x⁻¹)→False:=by
   intro h
   have h1:=sq_outside _ _ (Std.le_of_lt he) h
   have h2:=OrderedRing.mul_lt_mul_of_pos_right h1 hn
   have h3:=OrderedRing.mul_nonneg (sq_nonnegative (c.im x⁻¹)) (Std.le_of_lt hn)
   grind
 have hI:¬Bound eps (c.im x⁻¹)→False:=by
   intro h
   have h1:=sq_outside _ _ (Std.le_of_lt he) h
   have h2:=OrderedRing.mul_lt_mul_of_pos_right h1 hn
   have h3:=OrderedRing.mul_nonneg (sq_nonnegative (c.re x⁻¹)) (Std.le_of_lt hn)
   grind
 exact ⟨by by_cases h:Bound eps (c.re x⁻¹);exact h;exact False.elim (hR h),
   by by_cases h:Bound eps (c.im x⁻¹);exact h;exact False.elim (hI h)⟩
theorem c_inverse_diverging (sup:SupExists (K:=K))(c:Coords K F)(xs:Nat→F)(hOut:∀k,¬CBound c ((k+1:Nat):K) (xs k)):
 CConv c (fun k=>(xs k)⁻¹) 0:=by
 have h:∀eps,0<eps→∃N:Nat,∀k,N≤k→CBound c eps (xs k)⁻¹:=by
   intro eps he
   obtain ⟨N,hN⟩:=arch_from_sup sup eps⁻¹
   refine ⟨N,?_⟩
   intro k hk
   have h1:=nat_le (K:=K) (show N≤k+1 by omega)
   exact c_inverse_outside c _ _ _ he (by grind) (hOut k)
 refine ⟨?_,?_⟩
 · intro eps he
   obtain ⟨N,hN⟩:=h eps he
   refine ⟨N,?_⟩
   intro k hk;rw[c.zero_re]
   have h1:=(hN k hk).1
   unfold Bound at h1 ⊢;grind
 · intro eps he
   obtain ⟨N,hN⟩:=h eps he
   refine ⟨N,?_⟩
   intro k hk;rw[c.zero_im]
   have h1:=(hN k hk).2
   unfold Bound at h1 ⊢;grind
theorem complex_roots_eventually_bounded (sup:SupExists (K:=K))(c:Coords K F)(n:Nat)
 (cs:Nat→V (K:=F) (n+1))(p:V (K:=F) (n+1))(hC:∀i,CConv c (fun k=>cs k i) (p i))(hLead:p (Fin.last n)≠0):
 ∃B:K,0≤B∧∃N:Nat,∀k,N≤k→∀x,evalP n (cs k) x=0→CBound c B x:=by
 by_cases h:∃B:K,0≤B∧∃N:Nat,∀k,N≤k→∀x,evalP n (cs k) x=0→CBound c B x
 · exact h
 · exfalso
   have hBad:∀j:Nat,∃k:Nat,j≤k∧∃x,evalP n (cs k) x=0∧¬CBound c ((j+1:Nat):K) x:=by
     intro j
     by_cases hh:∃k:Nat,j≤k∧∃x,evalP n (cs k) x=0∧¬CBound c ((j+1:Nat):K) x
     · exact hh
     · exfalso
       apply h
       refine ⟨((j+1:Nat):K),nat_nonnegative (K:=K) _,j,?_⟩
       intro k hk x hx
       by_cases hB:CBound c ((j+1:Nat):K) x
       · exact hB
       · exfalso;exact hh ⟨k,hk,x,hx,hB⟩
   let φ:Nat→Nat:=fun j=>Classical.choose (hBad j)
   have hφ:∀j,j≤φ j:=fun j=>(Classical.choose_spec (hBad j)).1
   let xs:Nat→F:=fun j=>Classical.choose (Classical.choose_spec (hBad j)).2
   have hx:∀j,evalP n (cs (φ j)) (xs j)=0∧¬CBound c ((j+1:Nat):K) (xs j):=fun j=>Classical.choose_spec (Classical.choose_spec (hBad j)).2
   have hxne:∀j,xs j≠0:=by
     intro j hz
     have h:= (hx j).2
     rw[hz] at h
     apply h
     have hN:=nat_nonnegative (K:=K) (j+1)
     unfold CBound Bound
     rw[c.zero_re,c.zero_im];grind
   have hInv:=c_inverse_diverging sup c xs (fun j=>(hx j).2)
   have hConv:=cconv_rev c n (fun j=>cs (φ j)) p (fun j=>(xs j)⁻¹) 0
      (fun i=>cconv_reindex c _ _ (hC i) φ hφ) hInv
   have hRev:∀j,revP n (cs (φ j)) (xs j)⁻¹=0:=by
     intro j;rw[←reverse_identity n _ _ (hxne j),(hx j).1];grind
   have hZero:CConv c (fun j=>revP n (cs (φ j)) (xs j)⁻¹) 0:=by
     have he:(fun j=>revP n (cs (φ j)) (xs j)⁻¹)=(fun _=>0):=funext hRev
     rw[he];exact cconv_const c 0
   have he:=cconv_unique c _ _ _ hConv hZero
   rw[reverse_at_zero] at he
   exact hLead he
end KenyonComplexRoots
#print axioms KenyonComplexRoots.complex_roots_eventually_bounded

namespace KenyonComplexSquarefree
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonPolynomialBridge KenyonComplexCompact KenyonComplexRoots
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
def SimpleComplex (n:Nat)(p:V (K:=F) (n+1)):Prop:=∀x,evalP n p x=0→diffP n p x x≠0
theorem complex_squarefree_stable (sup:SupExists (K:=K))(c:Coords K F)(n:Nat)
 (cs:Nat→V (K:=F) (n+1))(p:V (K:=F) (n+1))(hC:∀i,CConv c (fun k=>cs k i) (p i))(hLead:p (Fin.last n)≠0)
 (hSimple:SimpleComplex n p):
 ∃N:Nat,∀k,N≤k→SimpleComplex n (cs k):=by
 by_cases h:∃N:Nat,∀k,N≤k→SimpleComplex n (cs k)
 · exact h
 · exfalso
   obtain ⟨B,hB,N,hN⟩:=complex_roots_eventually_bounded sup c n cs p hC hLead
   have hBad:∀j:Nat,∃k:Nat,j+N≤k∧∃x,evalP n (cs k) x=0∧diffP n (cs k) x x=0:=by
     intro j
     by_cases hh:∃k:Nat,j+N≤k∧∃x,evalP n (cs k) x=0∧diffP n (cs k) x x=0
     · exact hh
     · exfalso;apply h
       refine ⟨j+N,?_⟩
       intro k hk x hx hD
       exact hh ⟨k,hk,x,hx,hD⟩
   let φ:Nat→Nat:=fun j=>Classical.choose (hBad j)
   have hφ:∀j,j+N≤φ j:=fun j=>(Classical.choose_spec (hBad j)).1
   let xs:Nat→F:=fun j=>Classical.choose (Classical.choose_spec (hBad j)).2
   have hx:∀j,evalP n (cs (φ j)) (xs j)=0∧diffP n (cs (φ j)) (xs j) (xs j)=0:=fun j=>Classical.choose_spec (Classical.choose_spec (hBad j)).2
   have hBound:∀j,CBound c B (xs j):=fun j=>hN (φ j) (by have h:=hφ j;omega) (xs j) (hx j).1
   have bw:=scalar_bw_from_sup sup
   obtain ⟨a,α,hα,ha⟩:=bw (fun j=>c.re (xs j)) ⟨B,hB,fun j=>(hBound j).1⟩
   obtain ⟨b,β,hβ,hb⟩:=bw (fun j=>c.im (xs (α j))) ⟨B,hB,fun j=>(hBound (α j)).2⟩
   let z:=c.ofParts a b
   let ψ:Nat→Nat:=fun j=>α (β j)
   have hψ:∀j,j≤ψ j:=by
     intro j
     have h1:=increasing_ge α hα (β j)
     have h2:=increasing_ge β hβ j
     unfold ψ;omega
   have hz:CConv c (fun j=>xs (ψ j)) z:=by
     refine ⟨?_,?_⟩
     · rw[c.re_mk];exact conv_subseq _ _ ha β hβ
     · rw[c.im_mk];exact hb
   have hc:∀i,CConv c (fun j=>cs (φ (ψ j)) i) (p i):=by
     intro i
     apply cconv_reindex c _ _ (hC i)
     intro j;have h1:=hψ j;have h2:=hφ (ψ j);omega
   have heval:CConv c (fun j=>evalP n (cs (φ (ψ j))) (xs (ψ j))) (evalP n p z):=cconv_eval c _ _ _ _ _ hc hz
   have hder:CConv c (fun j=>diffP n (cs (φ (ψ j))) (xs (ψ j)) (xs (ψ j))) (diffP n p z z):=
      cconv_diff c _ _ _ _ _ _ _ hc hz hz
   have he:(fun j=>evalP n (cs (φ (ψ j))) (xs (ψ j)))=(fun _=>0):=funext (fun j=>(hx (ψ j)).1)
   have hd:(fun j=>diffP n (cs (φ (ψ j))) (xs (ψ j)) (xs (ψ j)))=(fun _=>0):=funext (fun j=>(hx (ψ j)).2)
   rw[he] at heval
   rw[hd] at hder
   have hz0:=cconv_unique c _ _ _ heval (cconv_const c 0)
   have hd0:=cconv_unique c _ _ _ hder (cconv_const c 0)
   exact hSimple z hz0 hd0
end KenyonComplexSquarefree
#print axioms KenyonComplexSquarefree.complex_squarefree_stable

