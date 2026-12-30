import R141ActualSliceData
import R141PaddedCapFamilies
namespace R141ClassNetIH
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141ActivePolarBound R141ActualSectionGeometry R141PointwiseMultiplicity R141GeneralCapFamilies R141PositiveRoots R141WeightedInduction R141WeightedDyadic R141WeightedNorm R141SymmetricSection R141MarkedOccupancy R141ActualSliceData R141PaddedCapFamilies
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nested_active_count {X:Type}{m:Nat}(p:Fin m→Prop)(E:Fin m→X→Prop)(x:X):
 countSet (K:=K) (fun i:Fin (activeList p).length=>E ((activeList p).get i)) x=
 countSet (K:=K) (fun i y=>p i∧E i y) x:=by
 classical
 rw[←active_count_set,←active_count_set]
 congr 1
 unfold activeList
 have hMap:List.map (fun i:Fin ((List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))).length=>
    ((List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))).get i) (List.ofFn (fun i=>i))=
    (List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i)):=by
   rw[List.map_ofFn]
   exact List.ofFn_getElem
 have h:=List.countP_map (p:=fun i:Fin m=>decide (E i x))
     (f:=fun i:Fin ((List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))).length=>((List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))).get i)
     (l:=List.ofFn (fun i=>i))
 rw[hMap,List.countP_eq_length_filter,List.countP_eq_length_filter,List.filter_filter] at h
 have hEq:(fun i:Fin m=>decide (E i x)&&decide (p i))=(fun i=>@decide (p i∧E i x) (Classical.propDecidable _)):=by
   funext i
   by_cases hp:p i <;> by_cases he:E i x <;> simp [hp,he]
 rw[hEq] at h
 have hLeft:((fun i:Fin m=>decide (E i x))∘(fun i:Fin ((List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))).length=>((List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))).get i))=
    (fun i=>@decide (E (((List.ofFn (fun i:Fin m=>i)).filter (fun i=>decide (p i))).get i) x) (Classical.propDecidable _)):=by
   funext i
   rfl
 rw[hLeft] at h
 exact h.symm
def GeneralSeparatedBound {A:Type}{d:Nat}(M:AffineVolumeModel d K)(P:Volume (V (K:=K) d) K)
 (normal:A→V (K:=K) d)(off:A→K)(v:V (K:=K) d→K)(pos:V (K:=K) d→Prop)(s ell hi C:K):Prop:=
 ∀m (u:Fin m→V (K:=K) d)(a:Fin m→K)(part:Fin m→V (K:=K) d→Prop),
 (∀i,M.valid (part i))→(∀i x,part i x→Capped (Body normal off) (u i) (a i) x)→
 (∀i j x,i≠j→part i x→¬part j x)→(∀i,ell*s≤M.vol (part i))→
 (∀i,M.vol (Capped (Body normal off) (u i) (a i))≤hi*s)→
 energy P v (countSet (fun i x=>Capped (Body normal off) (u i) (a i) x∧pos x))≤C*s*(m:K)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem layer_energy_from_separated {A:Type}{d m:Nat}(M:AffineVolumeModel d K)(P:Volume (V (K:=K) d) K)
 (normal:A→V (K:=K) d)(off:A→K)(v:V (K:=K) d→K)(pos:V (K:=K) d→Prop)(s ell hi C:K)
 (IH:GeneralSeparatedBound M P normal off v pos s ell hi C)
 (u:Fin m→V (K:=K) d)(a:Fin m→K)(part:Fin m→V (K:=K) d→Prop)
 (hP:∀i,M.valid (part i))(hSub:∀i x,part i x→Capped (Body normal off) (u i) (a i) x)
 (hDis:∀i j x,i≠j→part i x→¬part j x)(hLo:∀i,ell*s≤M.vol (part i))
 (hHi:∀i,M.vol (Capped (Body normal off) (u i) (a i))≤hi*s)
 (load:Fin m→Nat)(k:Nat):
 energy P v (layer (fun i x=>Capped (Body normal off) (u i) (a i) x∧pos x) load k)≤C*s*layerMass (K:=K) load k:=by
 let l:=activeList (fun i=>k<load i)
 let f:=fun i:Fin l.length=>l.get i
 have hf:∀i j,f i=f j→i=j:=fun i j=>nodup_get_injective l (active_list_nodup _) i j
 have h:=IH l.length (fun i=>u (f i)) (fun i=>a (f i)) (fun i=>part (f i))
   (fun i=>hP _) (fun i x=>hSub _ x) (fun i j x hij=>hDis _ _ x (fun he=>hij (hf i j he))) (fun i=>hLo _) (fun i=>hHi _)
 have he:(countSet (K:=K) (fun (i:Fin l.length) x=>Capped (Body normal off) (u (f i)) (a (f i)) x∧pos x))=
   layer (fun i x=>Capped (Body normal off) (u i) (a i) x∧pos x) load k:=by
   funext x
   exact nested_active_count (fun i=>k<load i) (fun i x=>Capped (Body normal off) (u i) (a i) x∧pos x) x
 have hm:(l.length:K)=layerMass (K:=K) load k:=active_count_set (fun i (_:Unit)=>k<load i) ()
 rw[he,hm] at h
 exact h
noncomputable def safeRatio {X:Type}(a:K)(w:X→K)(x:X):K:=open Classical in if 0<w x then a*(w x)⁻¹ else 1
theorem safe_ratio_pos {X:Type}(a:K)(ha:0<a)(w:X→K):∀x,0<safeRatio a w x:=by
 intro x;unfold safeRatio;split
 · next h=>exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr h)
 · grind
def classTestMassConstant (d:Nat):K:=2*coarseScale (K:=K) (d+1) 1*testMassConstant (K:=K) d
def classPartMassConstant (d:Nat):K:=
 power (2:K)⁻¹ d*(coarseScale (d+1) 1*(power (2*(power (2:K)⁻¹ d)⁻¹) d)⁻¹)*(2:K)⁻¹
noncomputable def classPolarBoundConstant (d:Nat)(lo hi:K):K:=
 polarMultiplicityConstant (d+1) lo hi*power (liftConstant (K:=K) d*(classTestMassConstant (K:=K) d)⁻¹*(classTestMassConstant (K:=K) d)⁻¹) d
theorem class_test_constant_pos (d:Nat):0<classTestMassConstant (K:=K) d:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (coarse_positive _ _)) (cap_constants (K:=K) d).2.1
theorem class_part_constant_pos (d:Nat):0<classPartMassConstant (K:=K) d:=by
 unfold classPartMassConstant
 have hr:0<2*(power (2:K)⁻¹ d)⁻¹:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (by grind) _))
 exact OrderedRing.mul_pos (OrderedRing.mul_pos (R141PoissonAnalytic.power_positive _ (by grind) _) (OrderedRing.mul_pos (coarse_positive _ _) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ hr _)))) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
theorem general_test_mass_identity (d:Nat)(a:K):
 classTestMassConstant (K:=K) d*a=
 power (12:K)⁻¹ d*(power (2:K)⁻¹ d*((coarseScale (d+1) 1*a)/power (2*(power (2:K)⁻¹ d)⁻¹) d)):=by
 unfold classTestMassConstant testMassConstant
 grind
theorem general_part_mass_bound (d:Nat)(a V:K)
 (h:power (2:K)⁻¹ d*((coarseScale (d+1) 1*a)/power (2*(power (2:K)⁻¹ d)⁻¹) d)≤2*V):
 classPartMassConstant (K:=K) d*a≤V:=by
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 unfold classPartMassConstant
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤(2:K)⁻¹ by grind)
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nat_power_cast (n d:Nat):((n^d:Nat):K)=power (n:K) d:=by
 induction d with
 |zero=>change ((1:Nat):K)=1;grind
 |succ d ih=>rw[Nat.pow_succ,Semiring.natCast_mul,ih];change power (n:K) d*(n:K)=(n:K)*power (n:K) d;grind
theorem test_ratio_bound (a b c G x:K)(ha:0<a)(hc:0<c)(hG:0<G)(hx:0<x)(hb:c*a≤b)(Y:K)(hY:Y≤G*x⁻¹*((a*b⁻¹)*(a*b⁻¹))):
 Y≤(G*c⁻¹*c⁻¹)*x⁻¹:=by
 have hB:0<b:=Std.lt_of_lt_of_le (OrderedRing.mul_pos hc ha) hb
 have hI:=inverse_order (c*a) b (OrderedRing.mul_pos hc ha) hb
 have hX:=OrderedRing.mul_le_mul_of_nonneg_left hI (Std.le_of_lt ha)
 have he:a*(c*a)⁻¹=c⁻¹:=by rw[Field.inv_mul];grind
 rw[he] at hX
 have hz:0≤a*b⁻¹:=OrderedRing.mul_nonneg (Std.le_of_lt ha) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hB))
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hX hz
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hX (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hc))
 have h3:=Std.le_trans h1 h2
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h3 (OrderedRing.mul_nonneg (Std.le_of_lt hG) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hx)))
 exact Std.le_trans hY (by grind)
end R141ClassNetIH
#print axioms R141ClassNetIH.layer_energy_from_separated

