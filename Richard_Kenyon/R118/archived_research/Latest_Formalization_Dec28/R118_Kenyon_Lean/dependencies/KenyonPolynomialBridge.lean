import KenyonRealRootStability
import R118RootCount
namespace KenyonPolynomialBridge
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def sliceCoeff (p:PolyCoeff K)(d:Nat):V (K:=K) (d+1):=fun i=>p i.val
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prefix_head (f:Nat→K)(n:Nat):pre f (n+1)=f 0+pre (fun i=>f (i+1)) n:=by
 induction n with
 |zero=>change 0+f 0=f 0+0;grind
 |succ n ih=>rw[prefix_succ,ih,prefix_succ];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem source_eval_horner (p:PolyCoeff K)(d:Nat)(x:K):evalP d (sliceCoeff p d) x=evalPoly p d x:=by
 induction d generalizing p with
 |zero=>unfold sliceCoeff evalPoly;change p 0=0+p 0*x^0;rw[Semiring.pow_zero];grind
 |succ d ih=>
   change p 0+x*evalP d (sliceCoeff (fun i=>p (i+1)) d) x=_
   rw[ih]
   unfold evalPoly
   rw[prefix_head (fun i=>p i*x^i) (d+1)]
   have h:(fun i:Nat=>p (i+1)*x^(i+1))=(fun i=>x*(p (i+1)*x^i)):=by funext i;rw[Semiring.pow_succ];grind
   rw[h,prefix_scale,Semiring.pow_zero]
   grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem derivative_tail_prefix (p:PolyCoeff K)(d:Nat)(x:K):
 pre (fun i:Nat=>(i:K)*p (i+1)*x^i) (d+1)=x*pre (fun i:Nat=>((i:K)+1)*p (i+2)*x^i) d:=by
 induction d generalizing p with
 |zero=>change 0+((0:Nat):K)*p 1*x^0=x*0;rw[Semiring.natCast_zero];grind
 |succ d ih=>rw[prefix_succ,ih,prefix_succ,Semiring.natCast_succ,Semiring.pow_succ];grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem source_deriv_horner (p:PolyCoeff K)(d:Nat)(x:K):
 diffP d (sliceCoeff p d) x x=derivEval p d x:=by
 induction d generalizing p with
 |zero=>rfl
 |succ d ih=>
   change evalP d (sliceCoeff (fun i=>p (i+1)) d) x+x*diffP d (sliceCoeff (fun i=>p (i+1)) d) x x=_
   rw[source_eval_horner,ih]
   unfold derivEval evalPoly
   have h:(fun i:Nat=>((i:K)+1)*p (i+1)*x^i)=(fun i=>p (i+1)*x^i+(i:K)*p (i+1)*x^i):=by funext i;grind
   rw[h,prefix_linear,derivative_tail_prefix]

def SourceRealRoots {m:Nat}(p:PolyCoeff K)(d:Nat)(r:V (K:=K) m):Prop:=
 (∀i j,r i=r j→i=j)∧(∀x,evalPoly p d x=0↔∃i,x=r i)∧(∀i,derivEval p d (r i)≠0)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem source_exact_real_roots_iff {m:Nat}(p:PolyCoeff K)(d:Nat)(r:V (K:=K) m):
 RootListExact (sliceCoeff p d) r↔SourceRealRoots p d r:=by
 unfold RootListExact SourceRealRoots
 simp only[source_eval_horner,source_deriv_horner]

theorem source_real_root_count_open {m:Nat}(sup:SupExists (K:=K))(p:PolyCoeff K)(d:Nat)(hLead:p d≠0)
 (r:V (K:=K) m)(hRoot:SourceRealRoots p d r):
 ∃δ:K,0<δ∧∀q:PolyCoeff K,(∀i:Nat,i≤d→Bound δ (q i-p i))→∃s:V (K:=K) m,SourceRealRoots q d s:=by
 have h:RootListExact (sliceCoeff p d) r:=(source_exact_real_roots_iff p d r).mpr hRoot
 obtain ⟨δ,hδ,hNear⟩:=exact_real_root_count_open sup d (sliceCoeff p d) hLead r h
 refine ⟨δ,hδ,?_⟩
 intro q hq
 obtain ⟨s,hs⟩:=hNear (sliceCoeff q d) (fun i=>hq i.val (by have h:=i.isLt;omega))
 exact ⟨s,(source_exact_real_roots_iff q d s).mp hs⟩

theorem source_real_root_count_stable {m:Nat}(sup:SupExists (K:=K))(ps:Nat→PolyCoeff K)(p:PolyCoeff K)(d:Nat)
 (hC:∀i:Nat,i≤d→Conv (fun k=>ps k i) (p i))(hLead:p d≠0)
 (r:V (K:=K) m)(hRoot:SourceRealRoots p d r):
 ∃N:Nat,∀k,N≤k→∃s:V (K:=K) m,SourceRealRoots (ps k) d s:=by
 obtain ⟨N,hN⟩:=exact_real_root_count_stable sup d (fun k=>sliceCoeff (ps k) d) (sliceCoeff p d)
   (fun i=>hC i.val (by have h:=i.isLt;omega)) hLead r ((source_exact_real_roots_iff p d r).mpr hRoot)
 refine ⟨N,?_⟩
 intro k hk
 obtain ⟨s,hs⟩:=hN k hk
 exact ⟨s,(source_exact_real_roots_iff (ps k) d s).mp hs⟩

end KenyonPolynomialBridge
#print axioms KenyonPolynomialBridge.prefix_head
#print axioms KenyonPolynomialBridge.source_eval_horner
#print axioms KenyonPolynomialBridge.derivative_tail_prefix
#print axioms KenyonPolynomialBridge.source_deriv_horner
#print axioms KenyonPolynomialBridge.source_exact_real_roots_iff
#print axioms KenyonPolynomialBridge.source_real_root_count_open
#print axioms KenyonPolynomialBridge.source_real_root_count_stable
