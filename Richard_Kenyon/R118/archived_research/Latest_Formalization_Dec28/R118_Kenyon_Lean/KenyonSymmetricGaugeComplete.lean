import KenyonUnitCircle
namespace KenyonSymmetricGaugeComplete
open Lean.Grind SmartRealCompactness R118Elimination R118Degree R118Symmetric R118SymmetricInverse R118RootCount R118Complete R118Gauge KenyonComplexCompact KenyonComplexEmbedding KenyonFTADirection KenyonUnitCircle
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast F:=Semiring.natCast
theorem symmetric_complete_gauge_classification (sup:SupExists (K:=K))(c:Coords K F)(m:Nat)(hm:2≤m):
 ∃rs:List F,rs.Nodup∧rs.length=m-1∧(∀z,symG m z=0↔z∈rs)∧(∀z,z∈rs→normSq c z=1)∧
 (∀W:FiniteTable m F,OriginalSymTarget m W↔∃z,z∈rs∧W=finiteSymTable m z)∧
 (∀z w,z∈rs→w∈rs→(finiteSymTable m z=finiteSymTable m w↔z=w))∧
 (∀z,z∈rs→(IsRealTable (embed c) (finiteSymTable m z)↔z=1∨(z= -1∧m%2=1)))∧
 (open Classical in (rs.filter (fun z=>decide (IsRealTable (embed c) (finiteSymTable m z)))).length=(if m%2=1 then 2 else 1))∧
 (open Classical in (rs.filter (fun z=>decide (¬IsRealTable (embed c) (finiteSymTable m z)))).length=(if m%2=1 then m-3 else m-2))∧
 (∀a b r c' a' b' r' c'':Nat→F,NonzeroRim a b r c' m→NonzeroRim a' b' r' c'' m→
   (GaugeEquivalent a b r c' a' b' r' c'' m↔∀i j,i<m→j<m→normalizedMatching a b r c' m i j=normalizedMatching a' b' r' c'' m i j)):=by
 classical
 obtain ⟨rs,hnd,hLen,hMem,hUnit,hReal,hNon⟩:=symmetric_complete_root_spectrum sup c m hm
 have hM:=nat_cast_nonzero c m (by omega)
 have hM1:=nat_pred_nonzero c m hm
 have h2:=two_nonzero c
 have hGeom:∀z,z∈rs→geom m z≠0:=fun z hz=>g_root_geom_nonzero m (by omega) hM h2 z ((hMem z).mpr hz)
 have hRT:∀z,z∈rs→(IsRealTable (embed c) (finiteSymTable m z)↔IsRealImage (embed c) z):=
   fun z hz=>table_real_iff (embed c) (embedding c) m hm hM z (hGeom z hz)
 refine ⟨rs,hnd,hLen,hMem,hUnit,?_,?_,?_,?_,?_,?_⟩
 · intro W
   rw[original_sym_target_iff m hm hM W,symmetric_target_iff_root m hm hM hM1 h2 W]
   constructor
   · rintro ⟨z,hz,hW⟩
     exact ⟨z,(hMem z).mp hz,hW⟩
   · rintro ⟨z,hz,hW⟩
     exact ⟨z,(hMem z).mpr hz,hW⟩
 · intro z w hz hw
   constructor
   · exact finite_sym_injective m hm hM z w (hGeom z hz) (hGeom w hw)
   · intro h;rw[h]
 · intro z hz
   rw[hRT z hz]
   exact real_image_root_iff (embed c) (embedding c) m hm z ((hMem z).mpr hz)
 · have hEq:rs.filter (fun z=>decide (IsRealTable (embed c) (finiteSymTable m z)))=
      rs.filter (fun z=>decide (IsRealImage (embed c) z)):=by
     apply List.filter_congr
     intro z hz
     rw[hRT z hz]
   rw[hEq];exact hReal
 · have hEq:rs.filter (fun z=>decide (¬IsRealTable (embed c) (finiteSymTable m z)))=
      rs.filter (fun z=>decide (¬IsRealImage (embed c) z)):=by
     apply List.filter_congr
     intro z hz
     rw[hRT z hz]
   rw[hEq];exact hNon
 · intro a b r c' a' b' r' c'' h h'
   exact gauge_iff_same_table a b r c' a' b' r' c'' m hm h h'
end KenyonSymmetricGaugeComplete
#print axioms KenyonSymmetricGaugeComplete.symmetric_complete_gauge_classification

