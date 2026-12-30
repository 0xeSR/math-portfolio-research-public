import KenyonJointParity
import KenyonChartOpen

namespace KenyonJointOpen
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonChartOpen KenyonComplexCompact KenyonComplexSquarefree KenyonComplexEmbedding KenyonJointParity
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
theorem marginal_coeff_open (sup:SupExists (K:=K))(m d:Nat)(u:Margins K)(hn:Normalized m u)
 (ρ:K)(hρ:0<ρ):
 ∃δ:K,0<δ∧∀v:Margins K,Normalized m v→MarginClose m u v δ→∀i,i≤d→Bound ρ (FPoly v.R v.C m v.T i-FPoly u.R u.C m u.T i):=by
 classical
 have hSingle:∀i:Fin (d+1),∃δ:K,0<δ∧∀v:Margins K,Normalized m v→MarginClose m u v δ→Bound ρ (FPoly v.R v.C m v.T i.val-FPoly u.R u.C m u.T i.val):=by
   intro i
   by_cases h:∃δ:K,0<δ∧∀v:Margins K,Normalized m v→MarginClose m u v δ→Bound ρ (FPoly v.R v.C m v.T i.val-FPoly u.R u.C m u.T i.val)
   · exact h
   · exfalso
     obtain ⟨es,hes,he⟩:=positive_null_from_sup sup
     have hBad:∀k,∃v:Margins K,Normalized m v∧MarginClose m u v (es k)∧¬Bound ρ (FPoly v.R v.C m v.T i.val-FPoly u.R u.C m u.T i.val):=by
       intro k
       by_cases hh:∃v:Margins K,Normalized m v∧MarginClose m u v (es k)∧¬Bound ρ (FPoly v.R v.C m v.T i.val-FPoly u.R u.C m u.T i.val)
       · exact hh
       · exfalso;apply h
         refine ⟨es k,hes k,?_⟩
         intro v hv hc
         by_cases hb:Bound ρ (FPoly v.R v.C m v.T i.val-FPoly u.R u.C m u.T i.val)
         · exact hb
         · exact False.elim (hh ⟨v,hv,hc,hb⟩)
     let v:Nat→Margins K:=fun k=>Classical.choose (hBad k)
     have hv:∀k,Normalized m (v k)∧MarginClose m u (v k) (es k)∧¬Bound ρ (FPoly (v k).R (v k).C m (v k).T i.val-FPoly u.R u.C m u.T i.val):=fun k=>Classical.choose_spec (hBad k)
     have hT:Conv (fun k=>(v k).T) u.T:=conv_by_bound _ _ _ he (fun k=>(hv k).2.1.1)
     have hR:∀j,Conv (fun k=>(v k).R j) (u.R j):=by
       intro j
       apply conv_by_bound _ _ _ he
       intro k
       by_cases h:j<m
       · exact ((hv k).2.1.2 j h).1
       · rw[((hv k).1.2.2 j (by omega)).1,(hn.2.2 j (by omega)).1]
         unfold Bound;have hp:=hes k;grind
     have hC:∀j,Conv (fun k=>(v k).C j) (u.C j):=by
       intro j
       apply conv_by_bound _ _ _ he
       intro k
       by_cases h:j<m
       · exact ((hv k).2.1.2 j h).2
       · rw[((hv k).1.2.2 j (by omega)).2,(hn.2.2 j (by omega)).2]
         unfold Bound;have hp:=hes k;grind
     have hConv:=conv_FPoly (fun k=>(v k).R) (fun k=>(v k).C) u.R u.C (fun k=>(v k).T) u.T m hR hC hT i.val
     obtain ⟨N,hN⟩:=hConv ρ hρ
     exact (hv N).2.2 (hN N (by omega))
 obtain ⟨δ,hδ,hNear⟩:=finite_radius (fun i:Fin (d+1)=>fun e=>∀v:Margins K,Normalized m v→MarginClose m u v e→Bound ρ (FPoly v.R v.C m v.T i.val-FPoly u.R u.C m u.T i.val)) hSingle (by
   intro i a b ha hab h v hv hc
   apply h v hv
   refine ⟨?_,?_⟩
   · have h:=hc.1;unfold Bound at h ⊢;grind
   · intro j hj
     have h:=hc.2 j hj;unfold Bound at h ⊢;grind)
 refine ⟨δ,hδ,?_⟩
 intro v hv hc i hi
 exact hNear ⟨i,by omega⟩ v hv hc
theorem full_joint_open_parity (sup:SupExists (K:=K))(c:Coords K F)(m s:Nat)(hm:2*s+2≤m):
 ∃u:Margins K,Normalized m u∧(∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)∧0<u.T∧
 ∃e:K,0<e∧∀v:Margins K,Normalized m v→MarginClose m u v e→
 ExactCount m (m-1-2*s) v∧ChartSafe m v∧AllComplexSimple c (FPoly v.R v.C m v.T) (m-1):=by
 obtain ⟨r,t,hSum,hTail,hPos,ht,ht1,hT,hDeg,hSimple,sr,hR⟩:=full_joint_parity sup c m s hm
 have hidx:m-1+1=m:=by omega
 rw[hidx] at hSum hTail hPos hT hDeg hSimple hR
 let u:Margins K:=⟨r,r,t⟩
 have hn:Normalized m u:=⟨hSum,hSum,fun i hi=>⟨hTail i hi,hTail i hi⟩⟩
 have hc:ExactCount m (m-1-2*s) u:=⟨hDeg,sr,hR⟩
 have hU:∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i:=fun i hi=>⟨hPos i hi,rfl,hT i hi⟩
 obtain ⟨δ,hδ,hNear⟩:=exact_count_open_in_marginals sup m _ (by omega) u hn hc
 obtain ⟨d,hd,hSafe⟩:=chart_safe_neighborhood m u hU ht
 obtain ⟨ρ,hρ,hComplex⟩:=complex_simple_open_real_coeff sup c (m-1) (FPoly u.R u.C m u.T) hDeg.2 hSimple
 obtain ⟨g,hg,hCoeff⟩:=marginal_coeff_open sup m (m-1) u hn ρ hρ
 obtain ⟨a,ha,h1,h2⟩:=SmartLiftedTouch.positive_small δ d hδ hd
 obtain ⟨e,he,h3,h4⟩:=SmartLiftedTouch.positive_small a g ha hg
 refine ⟨u,hn,hU,ht,e,he,?_⟩
 intro v hv hclose
 have hmono:∀b:K,e≤b→MarginClose m u v b:=by
   intro b hb
   refine ⟨?_,?_⟩
   · have h:=hclose.1;unfold Bound at h ⊢;grind
   · intro i hi;have h:=hclose.2 i hi;unfold Bound at h ⊢;grind
 exact ⟨hNear v hv (hmono δ (by grind)),hSafe v (hmono d (by grind)),hComplex _ (hCoeff v hv (hmono g h4))⟩
end KenyonJointOpen
#print axioms KenyonJointOpen.full_joint_open_parity

namespace KenyonComplexCounting
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonChartOpen KenyonComplexCompact KenyonComplexSquarefree KenyonComplexEmbedding KenyonJointParity KenyonJointOpen KenyonComplexUniformBase
variable {K F:Type} [Field K] [Field F]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
def SplitAll (F:Type)[Field F]:Prop:=
 ∀(p:PolyCoeff F)(d:Nat),exactDegree p d→∃roots:List F,roots.length=d∧p=(fun i=>p d*rootPoly roots i)
theorem map_exact_degree (c:Coords K F)(p:PolyCoeff K)(d:Nat)(h:exactDegree p d):
 exactDegree (mapPoly c p) d:=by
 refine ⟨?_,embed_nonzero c _ h.2⟩
 intro i hi;unfold mapPoly;rw[h.1 i hi,embed_zero]
theorem ofFn_nodup {A:Type}{n:Nat}(f:Fin n→A)(h:∀i j,f i=f j→i=j):(List.ofFn f).Nodup:=by
 induction n with
 |zero=>simp[List.ofFn]
 |succ n ih=>
   rw[List.ofFn_succ,List.nodup_cons]
   refine ⟨?_,ih (fun i=>f i.succ) (fun i j hij=>Fin.succ_inj.mp (h _ _ hij))⟩
   intro hm
   obtain ⟨i,hi⟩:=List.mem_ofFn.mp hm
   have he:=h i.succ 0 hi
   exact Fin.succ_ne_zero _ he
theorem exact_split_count {l:Nat}(c:Coords K F)(splitter:SplitAll F)(p:PolyCoeff K)(d:Nat)
 (hD:exactDegree p d)(hSimple:AllComplexSimple c p d)(r:V (K:=K) l)(hr:SourceRealRoots p d r):
 ∃xs:List F,xs.Nodup∧xs.length=d∧(∀z,evalPoly (mapPoly c p) d z=0↔z∈xs)∧
 (open Classical in (xs.filter (fun z=>decide (IsRealImage (embed c) z))).length=l)∧
 (open Classical in (xs.filter (fun z=>decide (¬IsRealImage (embed c) z))).length=d-l):=by
 classical
 obtain ⟨xs,hlen,hEq⟩:=splitter (mapPoly c p) d (map_exact_degree c p d hD)
 have hCoeff:(mapPoly c p) d≠0:=embed_nonzero c _ hD.2
 have hMem:∀z,evalPoly (mapPoly c p) d z=0↔z∈xs:=by
   intro z
   have he:=congrArg (fun q=>evalPoly q d z) hEq
   rw[eval_scale] at he
   have he':evalPoly (mapPoly c p) d z=(mapPoly c p) d*evalPoly (rootPoly xs) xs.length z:=by rw[hlen];exact he
   rw[he']
   constructor
   · intro h
     have hz:evalPoly (rootPoly xs) xs.length z=0:=by grind
     exact (eval_root_zero_iff xs z).mp hz
   · intro hz
     rw[(eval_root_zero_iff xs z).mpr hz];grind
 have hnd:xs.Nodup:=by
   apply root_deriv_nonzero_implies_nodup
   intro z hz hzD
   have hs:=hSimple z ((hMem z).mpr hz)
   have hE:=congrArg (fun q=>derivEval q d z) hEq
   rw[deriv_eval_scale,←hlen,hzD] at hE
   exact hs (by grind)
 let P:F→Bool:=fun z=>decide (IsRealImage (embed c) z)
 let ys:List F:=List.ofFn (fun i=>embed c (r i))
 have hY:ys.Nodup:=ofFn_nodup _ (fun i j h=>hr.1 i j (embed_inj c _ _ h))
 have hPerm:(xs.filter P).Perm ys:=by
   apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ hnd) hY).mpr
   intro z
   rw[List.mem_filter]
   change z∈xs∧decide (IsRealImage (embed c) z)=true↔z∈List.ofFn (fun i=>embed c (r i))
   rw[decide_eq_true_eq,List.mem_ofFn]
   constructor
   · rintro ⟨hz,⟨x,hx⟩⟩
     have hZ:evalPoly (mapPoly c p) d z=0:=(hMem z).mpr hz
     rw[←hx,←embed_eval c p d x,←embed_zero c] at hZ
     have hxR:evalPoly p d x=0:=embed_inj c _ _ hZ
     obtain ⟨i,hi⟩:=(hr.2.1 x).mp hxR
     exact ⟨i,by rw[←hi,hx]⟩
   · rintro ⟨i,hi⟩
     have hR:evalPoly p d (r i)=0:=(hr.2.1 _).mpr ⟨i,rfl⟩
     have hm:=embed_eval c p d (r i)
     rw[hR,embed_zero,hi] at hm
     exact ⟨(hMem z).mp hm.symm,⟨r i,hi⟩⟩
 have hlenP:(xs.filter P).length=l:=by
   have h:=hPerm.length_eq
   unfold ys at h
   rw[List.length_ofFn] at h
   exact h
 have hpart:=filter_partition_length xs P
 have hN:(xs.filter (fun z=>decide (¬IsRealImage (embed c) z))).length=d-l:=by
   have hE:(fun z=>decide (¬IsRealImage (embed c) z))=(fun z=> !(P z)):=by
     funext z;unfold P
     by_cases h:IsRealImage (embed c) z <;> simp[h]
   rw[hE]
   rw[hlenP,hlen] at hpart
   omega
 exact ⟨xs,hnd,hlen,hMem,hlenP,hN⟩
end KenyonComplexCounting
#print axioms KenyonComplexCounting.exact_split_count

namespace KenyonFullComplexRootSpectrum
open Lean.Grind R04PauliOperator R45ConvexHull SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonChartOpen KenyonComplexCompact KenyonComplexSquarefree KenyonComplexEmbedding KenyonJointParity KenyonJointOpen KenyonComplexUniformBase KenyonComplexCounting
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
theorem full_open_complex_root_spectrum (sup:SupExists (K:=K))(c:Coords K F)(splitter:SplitAll F)(m s:Nat)(hm:2*s+2≤m):
 ∃u:Margins K,Normalized m u∧(∀i,i<m→0<u.R i∧u.R i=u.C i∧u.T<1-u.R i)∧0<u.T∧
 ∃e:K,0<e∧∀v:Margins K,Normalized m v→MarginClose m u v e→
 ExactCount m (m-1-2*s) v∧ChartSafe m v∧AllComplexSimple c (FPoly v.R v.C m v.T) (m-1)∧
 ∃xs:List F,xs.Nodup∧xs.length=m-1∧(∀z,evalPoly (mapPoly c (FPoly v.R v.C m v.T)) (m-1) z=0↔z∈xs)∧
 (open Classical in (xs.filter (fun z=>decide (IsRealImage (embed c) z))).length=m-1-2*s)∧
 (open Classical in (xs.filter (fun z=>decide (¬IsRealImage (embed c) z))).length=2*s):=by
 obtain ⟨u,hn,hU,ht,e,he,hNear⟩:=full_joint_open_parity sup c m s hm
 refine ⟨u,hn,hU,ht,e,he,?_⟩
 intro v hv hc
 obtain ⟨hCount,hChart,hSimple⟩:=hNear v hv hc
 obtain ⟨hD,r,hr⟩:=hCount
 obtain ⟨xs,hnd,hLen,hMem,hreal,hnon⟩:=exact_split_count c splitter _ (m-1) hD hSimple r hr
 refine ⟨⟨hD,r,hr⟩,hChart,hSimple,xs,hnd,hLen,hMem,hreal,?_⟩
 omega
end KenyonFullComplexRootSpectrum
#print axioms KenyonFullComplexRootSpectrum.full_open_complex_root_spectrum

