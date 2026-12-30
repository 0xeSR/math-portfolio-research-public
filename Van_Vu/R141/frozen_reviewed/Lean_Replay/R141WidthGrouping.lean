import R141ActualWidthGeometry
namespace R141WidthGrouping
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies R141ClassNetIH R141RationalMoments R141ActualSliceCertificate R141ActualSliceTags R141ActualClassAssembly R141ActualWidthFamily R141CapWidth R141ActualWidthGeometry
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem width_dyadic_bin (sup:SupExists (K:=K))(q:Nat)(hq:0<q)(W v:K)(hW:0<W)(hv:0<v)(hvW:v≤W):
 ∃i:Nat,power (2:K)⁻¹ q*widthScale W q i<v∧v≤widthScale W q i:=by
 let r:=power (2:K)⁻¹ q
 have hr:0<r:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _
 have hLe:=power_index_antitone ((2:K)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr (by grind)) (by grind) 1 q hq
 have hr1:r<1:=by
   have hE:power (2:K)⁻¹ 1=(2:K)⁻¹:=by simp only[power];grind
   rw[hE] at hLe
   exact Std.lt_of_le_of_lt hLe (by grind)
 have hWi:0<W⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hW
 have hx:0<v*W⁻¹:=OrderedRing.mul_pos hv hWi
 have hx1:v*W⁻¹≤1:=by have H:=OrderedRing.mul_le_mul_of_nonneg_right hvW (show 0≤W⁻¹ by grind);grind
 obtain ⟨i,hi,hj⟩:=geometric_bin sup r _ hr hr1 hx hx1
 have he:∀i,power r i=power (2:K)⁻¹ (q*i):=by intro i;unfold r;rw[power_iterate]
 have hi':r*power r i<v*W⁻¹:=hi
 have h1:=OrderedRing.mul_lt_mul_of_pos_right hi' hW
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hj (show 0≤W by grind)
 rw[he] at h1 h2
 have hE:(v*W⁻¹)*W=v:=by
   have hN:W≠0:=by grind
   have hI:W⁻¹*W=1:=by grind
   rw[Semiring.mul_assoc,hI,Semiring.mul_one]
 rw[hE] at h1 h2
 refine ⟨i,?_,?_⟩
 · unfold widthScale;change r*(W*power (2:K)⁻¹ (q*i))<v;grind
 · unfold widthScale;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_tag_bound {m:Nat}(tag:Fin m→Nat):∃g:Nat,∀i,tag i<g:=by
 induction m with
 |zero=>exact ⟨0,fun i=>Fin.elim0 i⟩
 |succ m ih=>
   obtain ⟨g,hg⟩:=ih (fun i=>tag i.succ)
   refine ⟨g+tag 0+1,?_⟩
   intro l
   cases l using Fin.cases with
   |zero=>omega
   |succ i=>have h:=hg i;omega
noncomputable def groupList {m:Nat}(tag:Fin m→Nat)(i:Nat):List (Fin m):=activeList (fun l=>tag l=i)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem group_get_tag {m:Nat}(tag:Fin m→Nat)(i:Nat)(l:Fin (groupList tag i).length):tag ((groupList tag i).get l)=i:=
 (active_list_mem (fun t=>tag t=i) _).mp (List.get_mem _ _)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem group_get_injective {m:Nat}(tag:Fin m→Nat)(i:Nat)(a b:Fin (groupList tag i).length)(h:(groupList tag i).get a=(groupList tag i).get b):a=b:=
 nodup_get_injective _ (active_list_nodup _) a b h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem grouped_count_sum {Ω:Type}{m g:Nat}(tag:Fin m→Nat)(hTag:∀l,tag l<g)(D:Fin m→Ω→Prop)(x:Ω):
 sumV (fun i:Fin g=>countSet (K:=K) (fun l:Fin (groupList tag i.val).length=>D ((groupList tag i.val).get l)) x)=countSet D x:=by
 classical
 have h:∀i:Fin g,countSet (K:=K) (fun l:Fin (groupList tag i.val).length=>D ((groupList tag i.val).get l)) x=
   countSet (K:=K) (fun l y=>tag l=i.val∧D l y) x:=fun i=>nested_active_count (fun l=>tag l=i.val) D x
 have e:(fun i:Fin g=>countSet (K:=K) (fun l:Fin (groupList tag i.val).length=>D ((groupList tag i.val).get l)) x)=
   (fun i:Fin g=>countSet (K:=K) (fun l y=>tag l=i.val∧D l y) x):=by funext i;exact h i
 rw[e]
 unfold countSet
 rw[sumV_swap]
 congr 1
 funext l
 let k:Fin g:=⟨tag l,hTag l⟩
 have h1:(fun i:Fin g=>indicator (K:=K) (fun y=>tag l=i.val∧D l y) x)=(fun i=>unitV k i*indicator (K:=K) (D l) x):=by
   funext i
   unfold unitV
   by_cases hi:i=k
   · subst i;rw[if_pos rfl]
     have he:(fun y=>tag l=k.val∧D l y)=D l:=by funext y;apply propext;exact ⟨fun h=>h.2,fun h=>⟨rfl,h⟩⟩
     rw[he];grind
   · rw[if_neg hi]
     have hn:¬(tag l=i.val∧D l x):=fun h=>hi (Fin.ext h.1.symm)
     rw[ind_eq_zero (fun y=>tag l=i.val∧D l y) x hn];grind
 rw[h1,unit_sum]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem grouped_mass_sum {m g:Nat}(tag:Fin m→Nat)(hTag:∀l,tag l<g):
 sumV (fun i:Fin g=>((groupList tag i.val).length:K))=(m:K):=by
 have H:=grouped_count_sum (K:=K) tag hTag (fun _ (_:Unit)=>True) ()
 have e:(fun i:Fin g=>countSet (K:=K) (fun (_:Fin (groupList tag i.val).length) (_:Unit)=>True) ())=(fun i=>((groupList tag i.val).length:K)):=by
   funext i;unfold countSet
   have he:(fun (_:Fin (groupList tag i.val).length)=>indicator (K:=K) (fun (_:Unit)=>True) ())=(fun _=>1):=by funext l;exact ind_eq_one _ _ True.intro
   rw[he,sum_const];grind
 rw[e] at H
 unfold countSet at H
 have e':(fun (_:Fin m)=>indicator (K:=K) (fun (_:Unit)=>True) ())=(fun _=>1):=by funext l;exact ind_eq_one _ _ True.intro
 rw[e',sum_const] at H
 grind
end R141WidthGrouping
#print axioms R141WidthGrouping.width_dyadic_bin
#print axioms R141WidthGrouping.grouped_count_sum
#print axioms R141WidthGrouping.grouped_mass_sum

