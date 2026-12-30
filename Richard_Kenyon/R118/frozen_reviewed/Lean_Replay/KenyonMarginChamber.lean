import KenyonParityChambers
namespace KenyonMarginChamber
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure Margins (K:Type) where
 R:Nat→K
 C:Nat→K
 T:K
def Normalized (m:Nat)(u:Margins K):Prop:=pre u.R m=1∧pre u.C m=1∧∀i,m≤i→u.R i=0∧u.C i=0
def MarginClose (m:Nat)(u v:Margins K)(δ:K):Prop:=
 Bound δ (v.T-u.T)∧∀i,i<m→Bound δ (v.R i-u.R i)∧Bound δ (v.C i-u.C i)
def ExactCount (m l:Nat)(u:Margins K):Prop:=
 exactDegree (FPoly u.R u.C m u.T) (m-1)∧∃r:V (K:=K) l,SourceRealRoots (FPoly u.R u.C m u.T) (m-1) r
theorem eventually_nonzero (f:Nat→K)(a:K)(ha:a≠0)(hf:Conv f a):∃N:Nat,∀k,N≤k→f k≠0:=by
 classical
 let ε:K:=(if 0<a then a else -a)/2
 have hε:0<ε:=by unfold ε;split <;> grind
 obtain ⟨N,hN⟩:=hf ε hε
 refine ⟨N,?_⟩
 intro k hk hz
 have hb:=hN k hk
 rw[hz] at hb
 unfold Bound ε at hb
 split at hb <;> grind
theorem exact_count_open_in_marginals (sup:SupExists (K:=K))(m l:Nat)(hm:0<m)(u:Margins K)
 (hn:Normalized m u)(h:ExactCount m l u):
 ∃δ:K,0<δ∧∀v:Margins K,Normalized m v→MarginClose m u v δ→ExactCount m l v:=by
 classical
 by_cases ho:∃δ:K,0<δ∧∀v:Margins K,Normalized m v→MarginClose m u v δ→ExactCount m l v
 · exact ho
 · exfalso
   obtain ⟨es,hes,he⟩:=positive_null_from_sup sup
   have hBad:∀k,∃v:Margins K,Normalized m v∧MarginClose m u v (es k)∧¬ExactCount m l v:=by
     intro k
     by_cases h0:∃v:Margins K,Normalized m v∧MarginClose m u v (es k)∧¬ExactCount m l v
     · exact h0
     · exfalso;apply ho
       refine ⟨es k,hes k,?_⟩
       intro v hv hc
       by_cases hV:ExactCount m l v
       · exact hV
       · exact False.elim (h0 ⟨v,hv,hc,hV⟩)
   let v:Nat→Margins K:=fun k=>Classical.choose (hBad k)
   have hv:∀k,Normalized m (v k)∧MarginClose m u (v k) (es k)∧¬ExactCount m l (v k):=fun k=>Classical.choose_spec (hBad k)
   have hT:Conv (fun k=>(v k).T) u.T:=conv_by_bound _ _ _ he (fun k=>(hv k).2.1.1)
   have hR:∀i,Conv (fun k=>(v k).R i) (u.R i):=by
     intro i
     apply conv_by_bound _ _ _ he
     intro k
     by_cases hi:i<m
     · exact ((hv k).2.1.2 i hi).1
     · rw[((hv k).1.2.2 i (by omega)).1,(hn.2.2 i (by omega)).1]
       unfold Bound;have hp:=hes k;grind
   have hC:∀i,Conv (fun k=>(v k).C i) (u.C i):=by
     intro i
     apply conv_by_bound _ _ _ he
     intro k
     by_cases hi:i<m
     · exact ((hv k).2.1.2 i hi).2
     · rw[((hv k).1.2.2 i (by omega)).2,(hn.2.2 i (by omega)).2]
       unfold Bound;have hp:=hes k;grind
   obtain ⟨hD,r,hr⟩:=h
   obtain ⟨N,hN⟩:=exact_marginal_real_count_stable sup (fun k=>(v k).R) (fun k=>(v k).C) u.R u.C (fun k=>(v k).T) u.T m (m-1) hR hC hT hD.2 r hr
   obtain ⟨M,hM⟩:=eventually_nonzero _ _ hD.2 (conv_FPoly (fun k=>(v k).R) (fun k=>(v k).C) u.R u.C (fun k=>(v k).T) u.T m hR hC hT (m-1))
   let k:=max N M
   have hvN:Normalized m (v k):=(hv k).1
   apply (hv k).2.2
   refine ⟨⟨FPoly_degree_bound _ _ _ _ hm hvN.1 hvN.2.1,hM k (by unfold k;omega)⟩,hN k (by unfold k;omega)⟩
theorem full_open_parity_counts (sup:SupExists (K:=K))(m s:Nat)(hm:2*s+2≤m):
 ∃u:Margins K,Normalized m u∧(∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)∧0<u.T∧
 ExactCount m (m-1-2*s) u∧
 ∃δ:K,0<δ∧∀v:Margins K,Normalized m v→MarginClose m u v δ→ExactCount m (m-1-2*s) v:=by
 obtain ⟨r,t,hSum,hTail,hPos,ht,ht1,hT,hDeg,roots,hR⟩:=full_parity_real_root_spectrum sup m s hm
 have hidx:m-1+1=m:=by omega
 rw[hidx] at hSum hTail hPos hT hDeg hR
 let u:Margins K:=⟨r,r,t⟩
 have hn:Normalized m u:=⟨hSum,hSum,fun i hi=>⟨hTail i hi,hTail i hi⟩⟩
 have hc:ExactCount m (m-1-2*s) u:=⟨hDeg,roots,hR⟩
 exact ⟨u,hn,fun i hi=>⟨hPos i hi,rfl,hT i hi⟩,ht,hc,exact_count_open_in_marginals sup m _ (by omega) u hn hc⟩
end KenyonMarginChamber
#print axioms KenyonMarginChamber.exact_count_open_in_marginals
#print axioms KenyonMarginChamber.full_open_parity_counts

