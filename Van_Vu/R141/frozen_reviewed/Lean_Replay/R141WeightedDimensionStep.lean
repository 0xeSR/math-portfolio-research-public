
import R141IntervalWeightedBase
namespace R141WeightedInduction
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def classConstant (sup:SupExists (K:=K))(d:Nat)(G H A J:K):K:=
 power (posRoot sup (denom d) G) 2*J*posRoot sup d H*A
-- A slice net obtained from the cap-net theorem, paired with the actual
-- lift and polar incidence inequalities and the lower-dimensional IH.
structure SliceNetCertificate {Ω:Type}(sup:SupExists (K:=K))(P:Volume Ω K)(d i j:Nat)
 (w F:Ω→K)(count G H A a J:K) where
 m:Nat
 n:Nat
 k:Nat
 X:Ω→K
 Y:Ω→K
 hX:∀x,0<X x
 hY:∀x,0<Y x
 v:Ω→K
 hW:∀x,w x=power (posRoot sup (denom d) (X x)) 2
 hV:∀x,v x=posRoot sup (denom (d-1)) (Y x)
 hw:P.valid w
 hv:P.valid v
 D:Fin m→Ω→Prop
 E:Fin n→Ω→Prop
 hD:∀i,P.valid (indicator (D i))
 hE:∀i,P.valid (indicator (E i))
 assign:Fin m→Fin n
 test:Fin m→Fin k
 center:Fin n→Fin k→Ω
 cover:∀i x,D i x→E (assign i) x
 test_inside:∀i,D i (center (assign i) (test i))
 count_eq:F=countSet D
 mass_eq:(m:K)=count
 grid_count:(k:K)≤J
 lift_ratio:∀x,0<countSet (K:=K) D x→X x≤G*(coarseScale d i*coarseScale d j)⁻¹*(Y x*Y x)
 polar_power:∀p q,(∃l,assign l=p∧test l=q)→
    power (countSet (K:=K) D (center p q)) d≤H*(power (coarseScale d i*coarseScale d j) (d-1))⁻¹
 lower_dimensional:∀l:Nat,energy P v (layer E (assignmentLoad assign) l)≤A*a*layerMass (assignmentLoad assign) l

theorem slice_net_certificate_bound (sup:SupExists (K:=K)){Ω:Type}(P:Volume Ω K)(d i j:Nat)(hd:0<d)
 (w F:Ω→K)(count G H A a J:K)(hG:0<G)(hH:0<H)(hA:0≤A)(ha:0≤a)
 (data:SliceNetCertificate sup P d i j w F count G H A a J):
 energy P w F≤classConstant sup d G H A J*
 (power (posRoot sup d (coarseScale d i*coarseScale d j)) (d-1))⁻¹*
 (power (posRoot sup (denom d) (coarseScale d i*coarseScale d j)) 2)⁻¹*a*count:=by
 have h:=coarse_slice_net_bound sup P d i j hd data.X data.Y data.hX data.hY w data.v data.hW data.hV data.hw data.hv
   data.D data.E data.hD data.hE data.assign data.test data.center data.cover data.test_inside G H A a hG hH hA ha data.lift_ratio data.polar_power data.lower_dimensional
 rw[←data.count_eq,data.mass_eq] at h
 let x:=coarseScale (K:=K) d i*coarseScale d j
 have hx:0<x:=OrderedRing.mul_pos (coarse_positive d i) (coarse_positive d j)
 let u:= (power (posRoot sup d x) (d-1))⁻¹
 let v:= (power (posRoot sup (denom d) x) 2)⁻¹
 have hu:0<u:=Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (root_spec sup d hd _ hx).1 _)
 have hv:0<v:=Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (root_spec sup (denom d) (denom_pos d) _ hx).1 _)
 have hc1:0≤power (posRoot sup (denom d) G) 2:=Std.le_of_lt (R141PoissonAnalytic.power_positive _ (root_spec sup _ (denom_pos d) _ hG).1 _)
 have hc2:0≤posRoot sup d H:=Std.le_of_lt (root_spec sup d hd _ hH).1
 have hcount:0≤count:=by rw[←data.mass_eq];exact R141AdmissibleCoupling.nat_nonneg _
 let C:=power (posRoot sup (denom d) G) 2*posRoot sup d H*A*u*v*a*count
 have hC:0≤C:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hc1 hc2) hA) (by grind)) (by grind)) ha) hcount
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right data.grid_count hC
 change energy P w F≤classConstant sup d G H A J*u*v*a*count
 unfold classConstant C at *
 grind

structure ClassCertificate {d m:Nat}(sup:SupExists (K:=K))(P:Volume (V (K:=K) (d+1)) K)
 (w F:V (K:=K) (d+1)→K)(lo hi:Fin m→K)(W s:K)(n i j:Nat)(G H A J:K) where
 Q:Volume K K
 VV:VerticalVolume Q
 R:K→Volume (V (K:=K) d) K
 fib:FiberIntegral P Q R (fun x=>w x*(F x*F x))
 selected:Fin m→K→Prop
 selected_valid:∀l,Q.valid (indicator (selected l))
 near_end:∀l z,selected l z→lo l≤z∧z≤hi l∧
    (z-lo l≤coarseScale (K:=K) n i*W∨hi l-z≤coarseScale (K:=K) n i*W)
 slices:∀z,SliceNetCertificate sup (R z) n i j (fun x=>w (joinV z x)) (fun x=>F (joinV z x))
    (countSet selected z) G H A (coarseScale n j*s*W⁻¹) J

theorem class_certificate_bound (sup:SupExists (K:=K)){d m:Nat}(P:Volume (V (K:=K) (d+1)) K)
 (w F:V (K:=K) (d+1)→K)(lo hi:Fin m→K)(W s:K)(hW:0<W)(hs:0<s)
 (n i j:Nat)(hn:0<n)(G H A J:K)(hG:0<G)(hH:0<H)(hA:0≤A)(hJ:0≤J)
 (data:ClassCertificate sup P w F lo hi W s n i j G H A J):
 energy P w F≤(2*classConstant sup n G H A J*(m:K)*s)*classFactor sup n i j:=by
 have hC:0≤classConstant sup n G H A J:=by
   unfold classConstant
   have h1:=Std.le_of_lt (R141PoissonAnalytic.power_positive _ (root_spec sup _ (denom_pos n) _ hG).1 2)
   have h2:=Std.le_of_lt (root_spec sup n hn _ hH).1
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 hJ) h2) hA
 have ha:0≤coarseScale (K:=K) n j*s*W⁻¹:=
   Std.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos (coarse_positive n j) hs) (Field.IsOrdered.inv_pos_iff.mpr hW))
 exact integrate_coarse_class sup P data.Q data.VV data.R w F data.fib data.selected data.selected_valid lo hi W s
    (classConstant sup n G H A J) hW hs hC n i j hn data.near_end
    (fun z=>slice_net_certificate_bound sup (data.R z) n i j hn _ _ _ G H A _ J hG hH hA ha (data.slices z))
end R141WeightedInduction
#print axioms R141WeightedInduction.slice_net_certificate_bound
#print axioms R141WeightedInduction.class_certificate_bound

namespace R141WeightedInduction
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedDyadic R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure WidthFamilyCertificate {d m:Nat}(sup:SupExists (K:=K))(P:Volume (V (K:=K) (d+1)) K)
 (w F:V (K:=K) (d+1)→K)(lo hi:Fin m→K)(W s:K)(n:Nat)(G H A J:K) where
 MC:MonotoneVolume P
 active:V (K:=K) (d+1)→Fin m→Prop
 first:V (K:=K) (d+1)→Fin m→Nat
 second:V (K:=K) (d+1)→Fin m→Nat
 total_eq:F=tagTotal active
 full_valid:P.valid F
 class_valid:∀i j,P.valid (tagClass (K:=K) active first second i j)
 classes:∀i j,ClassCertificate sup P w (tagClass active first second i j) lo hi W s n i j G H A J

theorem width_family_certificate_bound (sup:SupExists (K:=K)){d m:Nat}(P:Volume (V (K:=K) (d+1)) K)
 (w F:V (K:=K) (d+1)→K)(hw:P.valid w)(hw0:∀x,0≤w x)
 (lo hi:Fin m→K)(W s:K)(hW:0<W)(hs:0<s)(n:Nat)(hn:0<n)(G H A J:K)
 (hG:0<G)(hH:0<H)(hA:0≤A)(hJ:0≤J)
 (data:WidthFamilyCertificate sup P w F lo hi W s n G H A J):
 energy P w F≤32*classConstant sup n G H A J*(m:K)*s:=by
 let C:=classConstant sup n G H A J
 have hC:0≤C:=by
   unfold C classConstant
   have h1:=Std.le_of_lt (R141PoissonAnalytic.power_positive _ (root_spec sup _ (denom_pos n) _ hG).1 2)
   have h2:=Std.le_of_lt (root_spec sup n hn _ hH).1
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 hJ) h2) hA
 have hB:0≤2*C*(m:K)*s:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hC)
   (R141AdmissibleCoupling.nat_nonneg m)) (by grind)
 have hFull:P.valid (tagTotal (K:=K) data.active):=by rw[←data.total_eq];exact data.full_valid
 have hClass:∀i j,energy P w (tagClass data.active data.first data.second i j)≤(2*C*(m:K)*s)*classFactor sup n i j:=by
   intro i j
   exact class_certificate_bound sup P w _ lo hi W s hW hs n i j hn G H A J hG hH hA hJ (data.classes i j)
 have h:=countable_dyadic_energy sup P data.MC w hw hw0 data.active data.first data.second hFull data.class_valid n hn _ hB hClass
 rw[←data.total_eq] at h
 change energy P w F≤32*C*(m:K)*s
 grind

-- A single complete step of the dimension induction. All subfamily
-- estimates enter through the exact lower-dimensional coefficient A
-- in the slice net certificates, not through a supplied class bound.
theorem weighted_dimension_step (sup:SupExists (K:=K)){d g:Nat}(P:Volume (V (K:=K) (d+1)) K)
 (ratio w:V (K:=K) (d+1)→K)(hRatio:∀x,0<ratio x)
 (hWdef:∀x,w x=posRoot sup (denom (d+1)) (ratio x))(hw:P.valid w)
 (N:V (K:=K) (d+1)→K)(F:Fin g→V (K:=K) (d+1)→K)(hF:∀i,P.valid (F i))
 (hTotal:N=(fun x=>sumV (fun i=>F i x)))
 (S:V (K:=K) (d+1)→Fin g→Prop)(hzero:∀x i,¬S x i→F i x=0)
 (m:Nat)(mGroup:Fin g→Nat)(hMass:sumV (fun i=>(mGroup i:K))=(m:K))
 (low high:∀i,Fin (mGroup i)→K)
 (W s:K)(hW:0<W)(hs:0<s)
 (Gwidth:K)(hGwidth:0<Gwidth)(lo hi:V (K:=K) (d+1)→K)
 (hLo:∀x,0<lo x)(hLH:∀x,lo x≤hi x)
 (hRange:∀x i,S x i→lo x≤widthScale W (denom (d+1)) i.val∧widthScale W (denom (d+1)) i.val≤hi x)
 (hRatioBound:∀x,hi x*(lo x)⁻¹≤Gwidth*ratio x)
 (G H A J:K)(hG:0<G)(hH:0<H)(hA:0≤A)(hJ:0≤J)
 (families:∀i,WidthFamilyCertificate sup P (fun x=>w x*w x) (F i) (low i) (high i)
      (widthScale W (denom (d+1)) i.val) s (d+1) G H A J):
 energy P w N≤160*posRoot sup (denom (d+1)) Gwidth*classConstant sup (d+1) G H A J*(m:K)*s:=by
 let C:=classConstant sup (d+1) G H A J
 let B:=fun i:Fin g=>32*C*(mGroup i:K)*s
 have hw2:P.valid (fun x=>w x*w x):=P.mul _ _ hw hw
 have hw20:∀x,0≤w x*w x:=by intro x;exact R141L2.sq_nonneg _
 have hGroup:∀i,energy P (fun x=>w x*w x) (F i)≤B i:=by
   intro i
   have hWg:0<widthScale W (denom (d+1)) i.val:=OrderedRing.mul_pos hW (R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _)
   exact width_family_certificate_bound sup P _ (F i) hw2 hw20 (low i) (high i) _ s hWg hs (d+1) (by omega)
     G H A J hG hH hA hJ (families i)
 have h:=width_group_root_absorption sup P (d+1) ratio w hRatio hWdef hw F hF S hzero W Gwidth hW hGwidth lo hi hLo hLH hRange hRatioBound B hGroup
 rw[←hTotal] at h
 have he:B=(fun i:Fin g=>(32*C*s)*(mGroup i:K)):=by funext i;unfold B;grind
 rw[he,sumV_scale,hMass] at h
 change energy P w N≤160*posRoot sup (denom (d+1)) Gwidth*C*(m:K)*s
 grind
end R141WeightedInduction
#print axioms R141WeightedInduction.width_family_certificate_bound
#print axioms R141WeightedInduction.weighted_dimension_step

