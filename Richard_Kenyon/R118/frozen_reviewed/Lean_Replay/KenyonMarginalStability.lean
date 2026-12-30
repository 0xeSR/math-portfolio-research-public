import KenyonPolynomialBridge
namespace KenyonMarginalStability
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def FPoly (R C:Nat→K)(m:Nat)(T:K):PolyCoeff K:= fun i=>T*DD R C m i-NN R C m i
theorem conv_pre (A:Nat→Nat→K)(a:Nat→K)(h:∀i,Conv (fun k=>A k i) (a i))(n:Nat):
 Conv (fun k=>pre (A k) n) (pre a n):=by
 induction n with
 |zero=>exact conv_const 0
 |succ n ih=>simp only [prefix_succ];exact conv_add _ _ _ _ ih (h n)
theorem conv_delta (R C:Nat→Nat→K)(r c:Nat→K)(hR:∀i,Conv (fun k=>R k i) (r i))(hC:∀i,Conv (fun k=>C k i) (c i))(i:Nat):
 Conv (fun k=>delta (R k) (C k) i) (delta r c i):=
 conv_sub _ _ _ _ (conv_pre R r hR i) (conv_pre C c hC i)
theorem conv_rootPoly_map (A:Nat→Nat→K)(a:Nat→K)(h:∀i,Conv (fun k=>A k i) (a i))(ls:List Nat):
 ∀i,Conv (fun k=>rootPoly (ls.map (A k)) i) (rootPoly (ls.map a) i):=by
 induction ls with
 |nil=>intro i;exact conv_const _
 |cons j ls ih=>
   intro i
   change Conv (fun k=>shiftPoly (rootPoly (ls.map (A k))) i-A k j*rootPoly (ls.map (A k)) i)
      (shiftPoly (rootPoly (ls.map a)) i-a j*rootPoly (ls.map a) i)
   apply conv_sub
   · cases i with
     |zero=>exact conv_const 0
     |succ i=>exact ih i
   · exact conv_mul _ _ _ _ (h j) (ih i)
theorem conv_FPoly (R C:Nat→Nat→K)(r c:Nat→K)(T:Nat→K)(t:K)(m:Nat)
 (hR:∀i,Conv (fun k=>R k i) (r i))(hC:∀i,Conv (fun k=>C k i) (c i))(hT:Conv T t):
 ∀i,Conv (fun k=>FPoly (R k) (C k) m (T k) i) (FPoly r c m t i):=by
 have hp:∀i,Conv (fun k=>PP (R k) (C k) m i) (PP r c m i):=
   conv_rootPoly_map _ _ (fun j=>conv_delta R C r c hR hC (j+1)) _
 have hq:∀i,Conv (fun k=>QQ (R k) (C k) m i) (QQ r c m i):=
   conv_rootPoly_map _ _ (fun j=>conv_add _ _ _ _ (conv_delta R C r c hR hC j) (hR j)) _
 have hd:∀i,Conv (fun k=>DD (R k) (C k) m i) (DD r c m i):=fun i=>conv_sub _ _ _ _ (hp i) (hq i)
 have hn:∀i,Conv (fun k=>NN (R k) (C k) m i) (NN r c m i):=by
   intro i
   apply conv_sub _ _ _ _ (hp i)
   cases i with
   |zero=>exact conv_const 0
   |succ i=>exact hd i
 intro i
 exact conv_sub _ _ _ _ (conv_mul _ _ _ _ hT (hd i)) (hn i)
theorem exact_marginal_real_count_stable {l:Nat}(sup:SupExists (K:=K))(R C:Nat→Nat→K)(r c:Nat→K)(T:Nat→K)(t:K)(m d:Nat)
 (hR:∀i,Conv (fun k=>R k i) (r i))(hC:∀i,Conv (fun k=>C k i) (c i))(hT:Conv T t)
 (hLead:FPoly r c m t d≠0)(roots:V (K:=K) l)(hRoot:SourceRealRoots (FPoly r c m t) d roots):
 ∃N:Nat,∀k,N≤k→∃s:V (K:=K) l,SourceRealRoots (FPoly (R k) (C k) m (T k)) d s:=
 source_real_root_count_stable sup _ _ d (fun i _=>conv_FPoly R C r c T t m hR hC hT i) hLead roots hRoot
end KenyonMarginalStability
#print axioms KenyonMarginalStability.exact_marginal_real_count_stable
