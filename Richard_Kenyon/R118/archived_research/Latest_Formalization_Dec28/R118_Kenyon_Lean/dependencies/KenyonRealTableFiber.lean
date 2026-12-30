import KenyonChartOpen
import R118Complete
namespace KenyonIndependentTable
open Lean.Grind R04PauliOperator SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity
variable {K:Type} [Field K]
local instance:NatCast K:=Semiring.natCast
def pairSum :List K→K
 |[]=>0
 |a::as=>a*sumOn as id+pairSum as
theorem sumOn_append_single (ls:List K)(x:K):sumOn (ls++[x]) id=sumOn ls id+x:=by
 induction ls with
 |nil=>change x+0=0+x;grind
 |cons a ls ih=>change a+sumOn (ls++[x]) id=a+sumOn ls id+x;rw[ih];grind
theorem pairSum_append (ls:List K)(x:K):pairSum (ls++[x])=pairSum ls+x*sumOn ls id:=by
 induction ls with
 |nil=>change x*0+0=0+x*0;grind
 |cons a ls ih=>
   have h:=sumOn_append_single ls x
   change a*sumOn (ls++[x]) id+pairSum (ls++[x])=a*sumOn ls id+pairSum ls+x*(a+sumOn ls id)
   rw[h,ih];grind
theorem root_poly_third (ls:List K)(h:2≤ls.length):rootPoly ls (ls.length-2)=pairSum ls:=by
 induction ls with
 |nil=>simp at h
 |cons a ls ih=>
   cases hs:ls.length with
   |zero=>simp[hs] at h
   |succ n=>
     cases n with
     |zero=>
       obtain ⟨b,bs,hb⟩:=List.exists_cons_of_ne_nil (show ls≠[] by intro h;rw[h] at hs;contradiction)
       subst ls
       have he:bs=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hs;omega)
       subst bs
       change 0-a*(0-b*1)=a*(b+0)+(b*0+0)
       grind
     |succ n=>
       have hidx:(a::ls).length-2=n+1:=by simp[hs]
       rw[hidx]
       change rootPoly ls n-a*rootPoly ls (n+1)=a*sumOn ls id+pairSum ls
       have h1:=ih (by omega)
       rw[hs] at h1
       have he:n+1+1-2=n:=by omega
       rw[he] at h1
       have h2:=root_poly_second ls (by omega)
       rw[hs] at h2
       have he2:n+1+1-1=n+1:=by omega
       rw[he2] at h2
       rw[h1,h2];grind
def pairPrefix (f:Nat→K):Nat→K
 |0=>0
 |n+1=>pairPrefix f n+pre f n*f n
theorem pairPrefix_list (f:Nat→K)(m:Nat):pairSum ((List.range m).map f)=pairPrefix f m:=by
 induction m with
 |zero=>rfl
 |succ m ih=>
   rw[List.range_succ,List.map_append,List.map_cons,List.map_nil,pairSum_append,ih]
   have h:sumOn ((List.range m).map f) id=pre f m:=by rw[sumOn_map,←prefix_range];rfl
   rw[h];change pairPrefix f m+f m*pre f m=pairPrefix f m+pre f m*f m;grind
theorem pairPrefix_add (p c:Nat→K)(m:Nat):
 pairPrefix (fun i=>p i+c i) m-pairPrefix p m=
 pre p m*pre c m-pre (fun i=>p i*c i) m+pairPrefix c m:=by
 induction m with
 |zero=>change 0-0=0*0-0+0;grind
 |succ m ih=>
   change pairPrefix (fun i=>p i+c i) m+pre (fun i=>p i+c i) m*(p m+c m)-(pairPrefix p m+pre p m*p m)=
      (pre p m+p m)*(pre c m+c m)-(pre (fun i=>p i*c i) m+p m*c m)+(pairPrefix c m+pre c m*c m)
   rw[prefix_linear];grind
theorem pref_square (c:Nat→K)(m:Nat):
 pre c m*pre c m=2*pairPrefix c m+pre (fun i=>c i*c i) m:=by
 induction m with
 |zero=>change 0*0=2*0+0;grind
 |succ m ih=>rw[prefix_succ,pairPrefix,prefix_succ];grind
theorem pref_self_forward (c:Nat→K)(m:Nat):
 pre (fun i=>pre c (i+1)*c i) m=pairPrefix c m+pre (fun i=>c i*c i) m:=by
 induction m with
 |zero=>change 0=0+0;grind
 |succ m ih=>rw[prefix_succ,ih,prefix_succ,pairPrefix,prefix_succ];grind
theorem pref_cross (r c:Nat→K)(m:Nat):
 pre (fun i=>pre r (i+1)*c i) m+pre (fun i=>r i*pre c i) m=pre r m*pre c m:=by
 induction m with
 |zero=>change 0+0=0*0;grind
 |succ m ih=>rw[prefix_succ,prefix_succ,prefix_succ,prefix_succ];grind
theorem NN_leading_independent (R C:Nat→K)(m:Nat)(hm:2≤m)(hR:pre R m=1)(hC:pre C m=1):
 NN R C m (m-1)=triangular R C 1 m:=by
 let p:Nat→K:=fun i=>delta R C (i+1)
 let q:Nat→K:=fun i=>delta R C i+R i
 have hp:PR R C m=(List.range m).map p:=rfl
 have hq:QR R C m=(List.range m).map q:=rfl
 have hlenP:=roots_length_P R C m
 have hlenQ:=roots_length_Q R C m
 have hPP:=root_poly_second (PR R C m) (by omega)
 rw[hlenP,hp,sumOn_map,←prefix_range] at hPP
 have hP2:=root_poly_third (PR R C m) (by omega)
 rw[hlenP,hp,pairPrefix_list] at hP2
 have hQ2:=root_poly_third (QR R C m) (by omega)
 rw[hlenQ,hq,pairPrefix_list] at hQ2
 have hidx:m-1=(m-2)+1:=by omega
 have hs:shiftPoly (DD R C m) (m-1)=DD R C m (m-2):=by rw[hidx];rfl
 have hNN:NN R C m (m-1)= -(pre p m)-pairPrefix p m+pairPrefix q m:=by
   unfold NN
   rw[hs]
   unfold DD PP QQ
   rw[hp,hq,hPP,hP2,hQ2]
   change -(pre p m)-(pairPrefix p m-pairPrefix q m)= -(pre p m)-pairPrefix p m+pairPrefix q m
   grind
 have hqeq:q=(fun i=>p i+C i):=by
   funext i;unfold q p
   have h:=delta_succ R C i;grind
 have hpair:=pairPrefix_add p C m
 rw[hC] at hpair
 have hpc:pre (fun i=>p i*C i) m=
    pre (fun i=>pre R (i+1)*C i) m-pre (fun i=>pre C (i+1)*C i) m:=by
   have h:(fun i=>p i*C i)=(fun i=>pre R (i+1)*C i-pre C (i+1)*C i):=by
     funext i;unfold p delta;grind
   rw[h,prefix_sub]
 have hself:=pref_self_forward C m
 have hsq:=pref_square C m
 rw[hC] at hsq
 have hcross:=pref_cross R C m
 rw[hR,hC] at hcross
 rw[triangular_formula,←prefix_range,hNN,hqeq]
 grind
theorem FPoly_lead_independent (R C:Nat→K)(m:Nat)(hm:2≤m)(hR:pre R m=1)(hC:pre C m=1)(T:K):
 FPoly R C m T (m-1)=T-triangular R C 1 m:=by
 unfold FPoly
 rw[DD_leading R C m (by omega) hR hC,NN_leading_independent R C m hm hR hC]
 grind
end KenyonIndependentTable
#print axioms KenyonIndependentTable.NN_leading_independent
#print axioms KenyonIndependentTable.FPoly_lead_independent

namespace KenyonNormalizedClassification
open Lean.Grind R04PauliOperator SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable
variable {K:Type} [Field K]
local instance:NatCast K:=Semiring.natCast
theorem delta_agree (R C R' C':Nat→K)(m:Nat)
 (hR:∀i,i<m→R i=R' i)(hC:∀i,i<m→C i=C' i)(j:Nat)(hj:j≤m):
 delta R C j=delta R' C' j:=by
 unfold delta
 rw[prefix_agree R R' j (fun i hi=>hR i (by omega)),prefix_agree C C' j (fun i hi=>hC i (by omega))]
theorem prod_agree (f g:Nat→K)(m:Nat)(h:∀i,i<m→f i=g i):productPrefix f m=productPrefix g m:=by
 induction m with
 |zero=>rfl
 |succ m ih=>change productPrefix f m*f m=productPrefix g m*g m;rw[ih (fun i hi=>h i (by omega)),h m (by omega)]
theorem P_Q_agree (R C R' C':Nat→K)(m:Nat)(k:K)
 (hR:∀i,i<m→R i=R' i)(hC:∀i,i<m→C i=C' i):
 Pval R C m k=Pval R' C' m k∧Qval R C m k=Qval R' C' m k:=by
 refine ⟨?_,?_⟩
 · unfold Pval;apply prod_agree;intro i hi;rw[delta_agree _ _ _ _ m hR hC (i+1) (by omega)]
 · unfold Qval;apply prod_agree;intro i hi;rw[delta_agree _ _ _ _ m hR hC i (by omega),hR i hi]
theorem inverse_agree (R C R' C':Nat→K)(m:Nat)(k:K)
 (hR:∀i,i<m→R i=R' i)(hC:∀i,i<m→C i=C' i):
 inverseT R C m k=inverseT R' C' m k∧∀i,i<m→inverseR R C k i=inverseR R' C' k i∧inverseC R C m k i=inverseC R' C' m k i:=by
 have ⟨hp,hq⟩:=P_Q_agree R C R' C' m k hR hC
 have ht:inverseT R C m k=inverseT R' C' m k:=by unfold inverseT;rw[hp,hq]
 have hX:∀i,i≤m→inverseX R C k i=inverseX R' C' k i:=by
   intro i;induction i with
   |zero=>intro _;rfl
   |succ i ih=>intro hi;unfold inverseX;rw[ih (by omega),delta_agree _ _ _ _ m hR hC (i+1) hi,delta_agree _ _ _ _ m hR hC i (by omega),hR i (by omega)]
 refine ⟨ht,?_⟩
 intro i hi
 constructor
 · unfold inverseR;rw[hR i hi,hX i (by omega)]
 · unfold inverseC;rw[ht,hX i (by omega),hX (i+1) (by omega)]
def Target (m:Nat)(v:Margins K)(r c:Nat→K)(t:K):Prop:=
 pre c m=1∧t≠0∧(∀i,i<m→rowSum r c t m i=v.R i∧colSum r c t m i=v.C i)∧triangular r c t m=v.T
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem target_forward (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0)(r c:Nat→K)(t:K)(h:Target m v r c t):
 let k:=kval r t m
 evalPoly (FPoly v.R v.C m v.T) (m-1) k=0∧
 t=inverseT v.R v.C m k∧∀i,i<m→r i=inverseR v.R v.C k i∧c i=inverseC v.R v.C m k i:=by
 rcases h with ⟨hc,ht0,hmarg,hTri⟩
 have hN:sumOn (List.range m) (rowSum r c t m)=1:=by
   rw[←prefix_range,prefix_agree _ v.R m (fun i hi=>(hmarg i hi).1),hn.1]
 have ht1:t≠1:=by
   intro ht;subst t
   have htble:∀i j,i<m→j<m→table r c 1 i j=table v.R v.C 1 i j:=by
     intro i j hi hj
     rw[t_one_table_unique r c m hc hN i j hi hj,(hmarg i hi).1,(hmarg j hj).2]
     unfold table;split <;> grind
   have hT:triangular r c 1 m=triangular v.R v.C 1 m:=(table_eq_marginals r c v.R v.C 1 1 m htble).2.2
   rw[hTri] at hT
   have hLeadEq:=FPoly_lead_independent v.R v.C m hm hn.1 hn.2.1 v.T
   exact hLead (by rw[hLeadEq,hT];grind)
 let R:=rowSum r c t m
 let C:=colSum r c t m
 let k:=kval r t m
 have hR:∀i,i<m→R i≠0:=by
   intro i hi;have h1:=(hmarg i hi).1;have h2:=(hs.1 i hi).1
   change R i=v.R i at h1;rw[h1];grind
 have hC:∀i,i<m→C i≠0:=by
   intro i hi;have h1:=(hmarg i hi).2;have h2:=(hs.1 i hi).2
   change C i=v.C i at h1;rw[h1];grind
 obtain ⟨hp,hq,hd,ht,htri,hinv⟩:=complete_normalized_elimination r c t m hc ht1 ht0 hN hR hC
 obtain ⟨hP,hQ⟩:=P_Q_agree R C v.R v.C m k (fun i hi=>(hmarg i hi).1) (fun i hi=>(hmarg i hi).2)
 change triangular r c t m=Pval R C m k/(Pval R C m k-Qval R C m k)-k at htri
 rw[hTri,hP,hQ] at htri
 change Pval R C m k-Qval R C m k≠0 at hd
 rw[hP,hQ] at hd
 have hRoot:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0:=by
   rw[FPoly_eval _ _ _ _ _ (by omega) hn.1 hn.2.1]
   grind
 have hIA:=inverse_agree R C v.R v.C m k (fun i hi=>(hmarg i hi).1) (fun i hi=>(hmarg i hi).2)
 have ht':t=inverseT R C m k:=ht
 rw[hIA.1] at ht'
 refine ⟨hRoot,ht',?_⟩
 intro i hi
 have hIn:=hinv i hi
 have hAg:=hIA.2 i hi
 exact ⟨hIn.1.symm.trans hAg.1,hIn.2.symm.trans hAg.2⟩
theorem target_reverse (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)(k:K)
 (hRoot:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 let r:=inverseR v.R v.C k
 let c:=inverseC v.R v.C m k
 let t:=inverseT v.R v.C m k
 Target m v r c t∧kval r t m=k:=by
 obtain ⟨ht,ht1,hc,hMr,hSum,hT,hK⟩:=chart_safe_inverse m (by omega) v hn hs k hRoot
 exact ⟨⟨hc,ht,fun i hi=>⟨(hMr i hi).2.2.1,(hMr i hi).2.2.2⟩,hT⟩,hK⟩
end KenyonNormalizedClassification
#print axioms KenyonNormalizedClassification.target_forward
#print axioms KenyonNormalizedClassification.target_reverse

namespace KenyonRealTableFiber
open Lean.Grind R04PauliOperator SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability R118Elimination R118Degree R118RootCount R118Complete KenyonPolynomialBridge KenyonMarginalStability KenyonSpokeExtension KenyonParityChambers KenyonMarginChamber KenyonChartValidity KenyonIndependentTable KenyonNormalizedClassification
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
abbrev Table (m:Nat)(K:Type):=Fin m→Fin m→K
def inverseTable (m:Nat)(v:Margins K)(k:K):Table m K:=fun i j=>
 table (inverseR v.R v.C k) (inverseC v.R v.C m k) (inverseT v.R v.C m k) i.val j.val
def TableTarget (m:Nat)(v:Margins K)(W:Table m K):Prop:=
 ∃r c:Nat→K,∃t:K,Target m v r c t∧∀i j,W i j=table r c t i.val j.val
theorem inverse_table_target (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)(k:K)
 (hRoot:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0):
 TableTarget m v (inverseTable m v k):=
 ⟨_,_,_,(target_reverse m hm v hn hs k hRoot).1,fun _ _=>rfl⟩
theorem exact_target_table_iff (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)
 (hLead:FPoly v.R v.C m v.T (m-1)≠0)(W:Table m K):
 TableTarget m v W↔∃k,evalPoly (FPoly v.R v.C m v.T) (m-1) k=0∧W=inverseTable m v k:=by
 constructor
 · rintro ⟨r,c,t,hT,hW⟩
   obtain ⟨hRoot,ht,hRC⟩:=target_forward m hm v hn hs hLead r c t hT
   refine ⟨_,hRoot,?_⟩
   funext i j
   rw[hW i j]
   unfold inverseTable table
   conv => lhs;rw[ht,(hRC i.val i.isLt).1,(hRC j.val j.isLt).2]
 · rintro ⟨k,hk,rfl⟩;exact inverse_table_target m hm v hn hs k hk
theorem inverse_table_injective (m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)(k l:K)
 (hK:evalPoly (FPoly v.R v.C m v.T) (m-1) k=0)(hL:evalPoly (FPoly v.R v.C m v.T) (m-1) l=0)
 (hEq:inverseTable m v k=inverseTable m v l):k=l:=by
 let r:=inverseR v.R v.C k
 let c:=inverseC v.R v.C m k
 let t:=inverseT v.R v.C m k
 let R:=inverseR v.R v.C l
 let C:=inverseC v.R v.C m l
 let T:=inverseT v.R v.C m l
 obtain ⟨ht,ht1,hc,hMr,hSum,hTr,hKv⟩:=chart_safe_inverse m (by omega) v hn hs k hK
 obtain ⟨hT,hT1,hC,hMR,hSumR,hTR,hLv⟩:=chart_safe_inverse m (by omega) v hn hs l hL
 have htab:∀i j,i<m→j<m→table r c t i j=table R C T i j:=by
   intro i j hi hj
   exact congrFun (congrFun hEq ⟨i,hi⟩) ⟨j,hj⟩
 have h00:=htab 0 0 (by omega) (by omega)
 have h01:=htab 0 1 (by omega) (by omega)
 have h10:=htab 1 0 (by omega) (by omega)
 have h11:=htab 1 1 (by omega) (by omega)
 unfold table at h00 h01 h10 h11
 simp only [if_false,show ¬(1:Nat)<0 by omega,show (0:Nat)<1 by omega,if_true,Nat.lt_irrefl] at h00 h01 h10 h11
 have hr0:r 0≠0:=(hMr 0 (by omega)).1
 have hr1:r 1≠0:=(hMr 1 (by omega)).1
 have hc0:c 0≠0:=(hMr 0 (by omega)).2.1
 have hc1:c 1≠0:=(hMr 1 (by omega)).2.1
 have hR0:R 0≠0:=(hMR 0 (by omega)).1
 have hR1:R 1≠0:=(hMR 1 (by omega)).1
 have hC0:C 0≠0:=(hMR 0 (by omega)).2.1
 have hC1:C 1≠0:=(hMR 1 (by omega)).2.1
 have hcross1:r 0*c 0*(r 1*c 1)=R 0*C 0*(R 1*C 1):=by grind
 have hcross2:r 0*c 1*(r 1*c 0*t)=R 0*C 1*(R 1*C 0*T):=by grind
 have htEq:t=T:=by
   have h1:r 0*c 0*(r 1*c 1)≠0:=by grind
   have h2:(r 0*c 0*(r 1*c 1))*t=(r 0*c 0*(r 1*c 1))*T:=by grind
   grind
 have hR0Eq:r 0=R 0:=by
   have h1:=row_formula r c t m 0 (by omega)
   have h2:=row_formula R C T m 0 (by omega)
   change pre c m=1 at hc
   change pre C m=1 at hC
   rw[hc] at h1;rw[hC] at h2
   change rowSum r c t m 0=r 0*(1+(t-1)*0) at h1
   change rowSum R C T m 0=R 0*(1+(T-1)*0) at h2
   have h3:rowSum r c t m 0=v.R 0:=(hMr 0 (by omega)).2.2.1
   have h4:rowSum R C T m 0=v.R 0:=(hMR 0 (by omega)).2.2.1
   grind
 have hCEq:∀i,i<m→c i=C i:=by
   intro i hi
   have h:=htab 0 i (by omega) hi
   unfold table at h
   rw[if_neg (by omega)] at h
   grind
 have hREq:∀i,i<m→r i=R i:=by
   intro i hi
   have h:=htab i i hi hi
   unfold table at h
   rw[if_neg (by omega)] at h
   have h1:=hCEq i hi
   have h2:c i≠0:=(hMr i hi).2.1
   grind
 have hpr:=prefix_agree r R m hREq
 change kval r t m=k at hKv
 change kval R T m=l at hLv
 unfold kval at hKv hLv
 rw[htEq,hpr] at hKv
 exact hKv.symm.trans hLv
theorem exact_real_table_count {l:Nat}(m:Nat)(hm:2≤m)(v:Margins K)(hn:Normalized m v)(hs:ChartSafe m v)
 (hCount:ExactCount m l v):
 ∃f:Fin l→Table m K,(∀i j,f i=f j→i=j)∧∀W,TableTarget m v W↔∃i,W=f i:=by
 obtain ⟨hD,roots,hRoots⟩:=hCount
 refine ⟨fun i=>inverseTable m v (roots i),?_,?_⟩
 · intro i j he
   apply hRoots.1
   exact inverse_table_injective m hm v hn hs _ _ ((hRoots.2.1 _).mpr ⟨i,rfl⟩) ((hRoots.2.1 _).mpr ⟨j,rfl⟩) he
 · intro W
   rw[exact_target_table_iff m hm v hn hs hD.2 W]
   constructor
   · rintro ⟨k,hk,hW⟩
     obtain ⟨i,hi⟩:=(hRoots.2.1 k).mp hk
     refine ⟨i,?_⟩
     change W=inverseTable m v (roots i)
     rw[←hi];exact hW
   · rintro ⟨i,rfl⟩;exact ⟨roots i,(hRoots.2.1 _).mpr ⟨i,rfl⟩,rfl⟩
end KenyonRealTableFiber
#print axioms KenyonRealTableFiber.exact_real_table_count

