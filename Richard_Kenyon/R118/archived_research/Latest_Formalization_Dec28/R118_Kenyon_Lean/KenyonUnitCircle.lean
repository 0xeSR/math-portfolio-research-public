import KenyonUnitCircleAlgebra
namespace KenyonUnitCircle
open Lean.Grind SmartRealCompactness R04PauliOperator R45ConvexHull R118Elimination R118Degree R118RimGraph R118Symmetric R118SymmetricInverse R118RootCount KenyonComplexCompact KenyonComplexEmbedding KenyonFTADirection KenyonFTASplit KenyonUnitCircleAlgebra
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
local instance:NatCast F:=Semiring.natCast
theorem nat_cast_nonzero (c:Coords K F)(m:Nat)(hm:0<m):(m:F)≠0:=by
 have hp:=pos_natCast (F:=K) m hm
 intro h
 have he:embed c (m:K)=(m:F):=inclusion_nat _ (embedding c) m
 rw[←he,←embed_zero c] at h
 have hz:=embed_inj c _ _ h
 grind
theorem two_nonzero (c:Coords K F):(2:F)≠0:=by
 intro h
 have he:(2:F)=1+1:=by grind
 rw[he] at h
 have hh:=congrArg c.re h
 rw[c.add_re,c.one_re,c.zero_re] at hh
 grind
theorem nat_pred_cast (m:Nat)(hm:0<m):((m-1:Nat):F)=(m:F)-1:=by
 have he:m-1+1=m:=by omega
 have hh:=congrArg (fun n:Nat=>(n:F)) he
 rw[Semiring.natCast_succ] at hh
 grind
theorem nat_pred_nonzero (c:Coords K F)(m:Nat)(hm:2≤m):(m:F)-1≠0:=by
 rw[←nat_pred_cast m (by omega)]
 exact nat_cast_nonzero c (m-1) (by omega)
theorem nat_succ_nonzero (c:Coords K F)(m:Nat):(m:F)+1≠0:=by
 rw[←Semiring.natCast_succ]
 exact nat_cast_nonzero c (m+1) (by omega)
theorem geom_split (sup:SupExists (K:=K))(c:Coords K F)(m:Nat)(hm:0<m):
 ∃rs:List F,rs.length=m-1∧geomPoly m=rootPoly rs:=by
 obtain ⟨rs,hL,hP⟩:=split_all_from_complete sup c (geomPoly m) (m-1) (geom_exact (F:=F) m hm)
 refine ⟨rs,hL,?_⟩
 rw[geom_lead m hm] at hP
 funext i
 have h:=congrFun hP i
 grind
theorem geom_root_unit (c:Coords K F)(m:Nat)(hm:0<m)(r:F)(h:geom m r=0):normSq c r=1:=
 normSq_root_unity c r m hm (geom_zero_pow m hm r h)
theorem geom_factor_logsum (sup:SupExists (K:=K))(c:Coords K F)(m:Nat)(hm:2≤m)(z:F)(hg:symG m z=0):
 ∃rs:List F,rs.length=m-1∧rs≠[]∧(∀r,r∈rs→normSq c r=1∧z≠r)∧
 sumOn rs (fun r=>2*c.re (z/(z-r))-1)=0:=by
 obtain ⟨rs,hL,hP⟩:=geom_split sup c m (by omega)
 have hF:geom m z≠0:=g_root_geom_nonzero m (by omega) (nat_cast_nonzero c m (by omega)) (two_nonzero c) z hg
 have hOut:z∉rs:=by
   intro h
   apply hF
   rw[←eval_geom_poly m (by omega),hP,←hL]
   exact eval_root_mem_zero rs z h
 have hN:rs≠[]:=by intro he;rw[he] at hL;simp at hL;omega
 have hUnit:∀r,r∈rs→normSq c r=1∧z≠r:=by
   intro r hr
   refine ⟨geom_root_unit c m (by omega) r ?_,fun he=>hOut (he.symm ▸ hr)⟩
   rw[←eval_geom_poly m (by omega),hP,←hL]
   exact eval_root_mem_zero rs r hr
 have hLog:geomD m z/geom m z=sumOn rs (fun r=>(z-r)⁻¹):=by
   rw[←geom_deriv m (by omega),←eval_geom_poly m (by omega),hP,←hL]
   exact log_derivative rs z hOut
 have hG:=symG_derivative_relation m (by omega) z
 rw[hg] at hG
 have hEq:2*z*(geomD m z/geom m z)=(m:F)-1:=by grind
 rw[hLog] at hEq
 have hS:sumOn rs (fun r=>z/(z-r))=z*sumOn rs (fun r=>(z-r)⁻¹):=by
   have hh:(fun r:F=>z/(z-r))=(fun r=>z*(z-r)⁻¹):=by funext r;grind
   rw[hh,sumOn_scale_left]
 have hSumF:sumOn rs (fun r=>2*(z/(z-r))-1)=0:=by
   rw[R118RimGraph.sum_sub,sumOn_scale_left,hS,sumOn_const,hL,nat_pred_cast m (by omega)]
   grind
 have hRe:=congrArg c.re hSumF
 rw[sumOn_re,c.zero_re] at hRe
 have hTerm:(fun r:F=>c.re (2*(z/(z-r))-1))=(fun r=>2*c.re (z/(z-r))-1):=by
   funext r
   have he:(2:F)*(z/(z-r))=z/(z-r)+z/(z-r):=by grind
   rw[he,re_sub,c.add_re,c.one_re]
   grind
 rw[hTerm] at hRe
 exact ⟨rs,hL,hN,hUnit,hRe⟩
theorem symmetric_root_unit_circle (sup:SupExists (K:=K))(c:Coords K F)(m:Nat)(hm:2≤m)(z:F)(hg:symG m z=0):
 normSq c z=1:=by
 obtain ⟨rs,hL,hN,hU,hSum⟩:=geom_factor_logsum sup c m hm z hg
 by_cases he:normSq c z=1
 · exact he
 · exfalso
   by_cases hLt:normSq c z<1
   · have hNeg:∀r,r∈rs→0< -(2*c.re (z/(z-r))-1):=by
       intro r hr
       have hUr:=hU r hr
       have hI:=real_ratio_identity c z r hUr.2
       rw[hUr.1] at hI
       have hDen:=normSq_pos c (z-r) (by grind)
       by_cases hn:0< -(2*c.re (z/(z-r))-1)
       · exact hn
       · exfalso
         have hP:=OrderedRing.mul_nonneg (show 0≤2*c.re (z/(z-r))-1 by grind) (Std.le_of_lt hDen)
         grind
     have hP:=sumOn_positive rs hN (fun r=> -(2*c.re (z/(z-r))-1)) hNeg
     have hMap:(fun r:F=> -(2*c.re (z/(z-r))-1))=(fun r=>(-1:K)*(2*c.re (z/(z-r))-1)):=by funext r;grind
     rw[hMap,sumOn_scale_left,hSum] at hP
     grind
   · have hPos:∀r,r∈rs→0<2*c.re (z/(z-r))-1:=by
       intro r hr
       have hUr:=hU r hr
       have hI:=real_ratio_identity c z r hUr.2
       rw[hUr.1] at hI
       have hDen:=normSq_pos c (z-r) (by grind)
       by_cases hn:0<2*c.re (z/(z-r))-1
       · exact hn
       · exfalso
         have hP:=OrderedRing.mul_nonneg (show 0≤ -(2*c.re (z/(z-r))-1) by grind) (Std.le_of_lt hDen)
         grind
     have hP:=sumOn_positive rs hN _ hPos
     rw[hSum] at hP
     grind
theorem symmetric_complete_root_spectrum (sup:SupExists (K:=K))(c:Coords K F)(m:Nat)(hm:2≤m):
 ∃rs:List F,rs.Nodup∧rs.length=m-1∧(∀z,symG m z=0↔z∈rs)∧
 (∀z,z∈rs→normSq c z=1)∧
 (open Classical in (rs.filter (fun z=>decide (IsRealImage (embed c) z))).length=(if m%2=1 then 2 else 1))∧
 (open Classical in (rs.filter (fun z=>decide (¬IsRealImage (embed c) z))).length=(if m%2=1 then m-3 else m-2)):=by
 have hM:=nat_cast_nonzero c m (by omega)
 have hM1:=nat_pred_nonzero c m hm
 have hM2:=nat_succ_nonzero c m
 have h2:=two_nonzero c
 obtain ⟨rs,hL,hP⟩:=split_all_from_complete sup c (gPoly m) (m-1) (g_exact_degree m (by omega) hM1)
 have hSplit:SplitSymG m rs:=by
   refine ⟨hL,?_⟩
   intro i
   have h:=congrFun hP i
   rw[g_leading m (by omega)] at h
   exact h
 obtain ⟨hnd,hlen,hmem⟩:=split_root_bijection m hm hM hM1 hM2 h2 rs hSplit
 obtain ⟨_,hReal,hNon⟩:=split_exact_real_count (embed c) (embedding c) m hm hM hM1 hM2 h2 rs hSplit
 exact ⟨rs,hnd,hlen,hmem,fun z hz=>symmetric_root_unit_circle sup c m hm z ((hmem z).mpr hz),hReal,hNon⟩
end KenyonUnitCircle
#print axioms KenyonUnitCircle.symmetric_root_unit_circle
#print axioms KenyonUnitCircle.symmetric_complete_root_spectrum

