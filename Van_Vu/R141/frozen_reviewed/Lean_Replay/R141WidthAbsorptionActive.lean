import R141WidthGrouping
namespace R141WidthAbsorptionActive
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible R141WeightedDyadic R141WeightedInduction
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem width_group_root_absorption_active (sup:SupExists (K:=K)){Ω:Type}{n:Nat}(P:Volume Ω K)
 (d:Nat)(ratio w:Ω→K)(hRatio:∀x,0<ratio x)(hWdef:∀x,w x=posRoot sup (denom d) (ratio x))
 (hw:P.valid w)
 (F:Fin n→Ω→K)(hF:∀i,P.valid (F i))(S:Ω→Fin n→Prop)(hzero:∀x i,¬S x i→F i x=0)
 (W G:K)(hW:0<W)(hG:0<G)(lo hi:Ω→K)(hLo:∀x,0<lo x)(hLH:∀x,lo x≤hi x)
 (hRange:∀x i,S x i→lo x≤widthScale W (denom d) i.val∧widthScale W (denom d) i.val≤hi x)
 (hRatioBound:∀x,(∃i,S x i)→hi x*(lo x)⁻¹≤G*ratio x)
 (B:V (K:=K) n)(hB:∀i,energy P (fun x=>w x*w x) (F i)≤B i):
 energy P w (fun x=>sumV (fun i=>F i x))≤5*posRoot sup (denom d) G*sumV B:=by
 let C:=5*posRoot sup (denom d) G
 have hq:0<denom d:=denom_pos d
 have hC:0≤C:=by unfold C;have h:=(root_spec sup _ hq G hG).1;grind
 have hw0:∀x,0≤w x:=by intro x;rw[hWdef];exact Std.le_of_lt (root_spec sup _ hq _ (hRatio x)).1
 have hCount:∀x,sumV (indicator (S x))≤C*w x:=by
   intro x
   by_cases hAct:∃i,S x i
   · have h:=width_active_count sup (denom d) hq W (lo x) (hi x) hW (hLo x) (hLH x) (S x) (hRange x)
     have hPos:0<hi x*(lo x)⁻¹:=OrderedRing.mul_pos (by have h:=hLo x;have hh:=hLH x;grind) (Field.IsOrdered.inv_pos_iff.mpr (hLo x))
     have hR:=root_mono sup _ hq _ _ hPos (hRatioBound x hAct)
     rw[root_mul sup _ hq G (ratio x) hG (hRatio x)] at hR
     have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hR (show 0≤(5:K) by grind)
     have he:countSet (K:=K) (fun i (_:Unit)=>S x i) ()=sumV (indicator (S x)):=by rfl
     rw[he] at h
     rw[hWdef x]
     unfold C
     grind
   · have he:(indicator (K:=K) (S x))=(fun _=>0):=by funext i;exact ind_eq_zero _ _ (fun hi=>hAct ⟨i,hi⟩)
     rw[he,sum_zero]
     exact OrderedRing.mul_nonneg hC (hw0 x)
 exact width_groups_energy P w hw hw0 F hF S hzero C hC hCount B hB


end R141WidthAbsorptionActive
#print axioms R141WidthAbsorptionActive.width_group_root_absorption_active

