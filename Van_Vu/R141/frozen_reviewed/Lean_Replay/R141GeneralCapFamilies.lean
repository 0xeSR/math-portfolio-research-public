import R141ActualCapFamilies
import R141ActualCapMetadataV2
import R141ActualScaleCount
import R141FlattenScaleNet
namespace R141GeneralCapFamilies
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141CapCutVolume R141ScaleLocalization R141ActualScaleCount R141FlattenScaleNet SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141ActualCapFamilies R141ActualCapMetadataV2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
structure GeneralScaleFamily {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(slo shi:K) where
 m:Nat
 u:Fin m→V (K:=K) d
 a:Fin m→K
 cent:∀i,VolumeCentroid M (Capped (Body normal off) (u i) (a i))
 big:Fin m→V (K:=K) d→Prop
 tests:Fin m→List (V (K:=K) d→Prop)
 cap_mass:∀i,slo≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤shi
 half_disjoint:∀i j,i≠j→∀x,(HalfShape normal off (centroid (cent i)) x∧Capped (Body normal off) (u i) (a i) x)→
   ¬(HalfShape normal off (centroid (cent j)) x∧Capped (Body normal off) (u j) (a j) x)
 half_mass:∀i,let r:=2*(power (2:K)⁻¹ d)⁻¹
   power (2:K)⁻¹ d*((slo)/power r d)≤2*M.vol (fun x=>HalfShape normal off (centroid (cent i)) x∧Capped (Body normal off) (u i) (a i) x)
 big_valid:∀i,M.valid (big i)
 big_sub:∀i x,big i x→Body normal off x
 big_mass:∀i,let r:=2*(power (2:K)⁻¹ d)⁻¹
   M.vol (big i)≤power (3*r+3) d*shi
 big_original:∀i x,Capped (Body normal off) (u i) (a i) x→big i x
 test_count:∀i,((tests i).length:K)≤power (97:K) d
 test_valid:∀i T,T∈tests i→M.valid T
 test_sub:∀i T,T∈tests i→∀x,T x→Body normal off x
 test_mass:∀i T,T∈tests i→let r:=2*(power (2:K)⁻¹ d)⁻¹
   power (12:K)⁻¹ d*(power (2:K)⁻¹ d*((slo)/power r d))≤M.vol T
 cover:∀u a,slo≤M.vol (Capped (Body normal off) u a)→M.vol (Capped (Body normal off) u a)≤shi→
   ∃i,∃T,T∈tests i∧(∀x,T x→Capped (Body normal off) u a x)∧(∀x,Capped (Body normal off) u a x→big i x)
theorem general_scale_family_with_metadata (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))(R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (x0:V (K:=K) d)(hx0:Body normal off x0)(slo shi:K)(hslo:0<slo)
 (hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a))):

 ∃F:GeneralScaleFamily M normal off slo shi,∃b:Fin F.m→K,∃p:Fin F.m→V (K:=K) d,
 (∀i,F.big i=Capped (Body normal off) (F.u i) (b i))∧
 (∀i,Body normal off (p i)∧∀x,Body normal off x→dot (F.u i) (p i)≤dot (F.u i) x)∧
 (∀i,let r:=2*(power (2:K)⁻¹ d)⁻¹
   b i-dot (F.u i) (p i)=(3*r+3)*(F.a i-dot (F.u i) (p i)))∧
 (∀i T,T∈F.tests i→∃z,T z∧∀v,T (add z v)→T (sub z v)):=by
 classical
 let A0:=Body normal off
 have hpExists:∀u:V (K:=K) d,∃p,A0 p∧∀x,A0 x→dot u p≤dot u x:=fun u=>body_support_min sup normal off x0 u R hR hBox hx0
 let p:=fun u=>Classical.choose (hpExists u)
 have hp:∀u,A0 (p u)∧∀x,A0 x→dot u (p u)≤dot u x:=fun u=>Classical.choose_spec (hpExists u)
 let ν:=extendNormals normal
 let β:=extendOffsets off p
 have hBodyEq:Body ν β=A0:=extended_body_equal normal off p (fun u=>(hp u).2)
 have hBody':M.valid (Body ν β):=by rw[hBodyEq];exact hBody
 have hBox':Box R (Body ν β):=by rw[hBodyEq];exact hBox
 let I:Type:={z:V (K:=K) d×K // slo≤M.vol (Capped A0 z.1 z.2)∧M.vol (Capped A0 z.1 z.2)≤shi}
 let dir:I→Sum A (V (K:=K) d):=fun i=>Sum.inr i.val.1
 let hh:=fun i:I=>i.val.2-dot i.val.1 (p i.val.1)
 have hCapEq:∀i:I,CapHeight ν β (dir i) (hh i)=Capped A0 i.val.1 i.val.2:=fun i=>extended_cap_equal normal off p (fun u=>(hp u).2) i.val.1 i.val.2
 let D:=fun i:I=>Classical.choice (hCent i.val.1 i.val.2 (Std.lt_of_lt_of_le hslo i.property.1))
 let data:=fun i:I=>cast (congrArg (VolumeCentroid M) (hCapEq i).symm) (D i)
 let g:=fun i:I=>centroid (data i)
 have hg:∀i,g i=centroid (D i):=by
   intro i
   exact centroid_transport M _ _ (hCapEq i) (D i)
 have hCapV:∀i:I,slo≤M.vol (CapHeight ν β (dir i) (hh i))∧M.vol (CapHeight ν β (dir i) (hh i))≤shi:=by intro i;rw[hCapEq];exact i.property
 have hpSup:∀i:I,Body ν β (p i.val.1)∧height (ν (dir i)) (β (dir i)) (p i.val.1)=0:=by
   intro i
   refine ⟨by rw[hBodyEq];exact (hp i.val.1).1,?_⟩
   unfold ν β dir extendNormals extendOffsets height
   grind
 obtain ⟨l,grid,hDis,hHalf,hBig,hGrid,hTest,hCover⟩:=full_cap_net_centroid sup M ν β hBody' R hR hBox' dir hh (fun i=>p i.val.1) slo shi hslo data hCapV hpSup
 let r:=2*(power (2:K)⁻¹ d)⁻¹
 let big:=fun i:Fin l.length=>CapHeight ν β (dir (l.get i)) ((3*r+3)*hh (l.get i))
 let Test:=fun (i:I) (z:{z:V (K:=K) d // TransSet (g i) (DilSet 4 (Shape ν β (g i))) z})=>TestBody ν β (g i) z.val
 let tests:=fun i:Fin l.length=>((grid (l.get i)).filter (fun z=>∀x,Test (l.get i) z x→A0 x)).map (Test (l.get i))
 have hHalfEq:∀i:I,HalfShape ν β (g i)=HalfShape normal off (centroid (D i)):=by
   intro i
   unfold HalfShape
   rw[shape_equal_of_body_equal ν β normal off hBodyEq (g i),hg i]
 have hTestProp:∀i T,T∈tests i→∃z,z∈grid (l.get i)∧(∀x,Test (l.get i) z x→A0 x)∧T=Test (l.get i) z:=by
   intro i T hT
   obtain ⟨z,hZ,hEq⟩:=List.mem_map.mp hT
   have hF:=List.mem_filter.mp hZ
   exact ⟨z,hF.1,of_decide_eq_true hF.2,hEq.symm⟩
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (R141PoissonAnalytic.power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _))
 refine ⟨⟨l.length,(fun i=>(l.get i).val.1),(fun i=>(l.get i).val.2),(fun i=>D (l.get i)),big,tests,(fun i=>(l.get i).property),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
   (fun i=>(3*r+3)*hh (l.get i)+dot (l.get i).val.1 (p (l.get i).val.1)),
   (fun i=>p (l.get i).val.1),?_,?_,?_,?_⟩
 · intro i j hij x hi hj
   have h:=disjointList_get _ l hDis i j hij x
   apply h
   · rw[hHalfEq,hCapEq];exact hi
   · rw[hHalfEq,hCapEq];exact hj
 · intro i
   have h:=hHalf (l.get i) (List.get_mem l i)
   rw[hHalfEq,hCapEq] at h
   exact h
 · intro i
   have he:big i=Capped (Body ν β) (ν (dir (l.get i))) ((3*r+3)*hh (l.get i)-β (dir (l.get i))):=by funext x;apply propext;unfold big CapHeight Capped height;grind
   rw[he]
   exact M.cap_valid _ hBody' _ _
 · intro i x hx
   have hx':Body ν β x:=hx.1
   rwa[hBodyEq] at hx'
 · intro i
   exact hBig (l.get i) (List.get_mem l i)
 · intro i x hx
   have hi:= (centroid_cap_outline M ν β (dir (l.get i)) (hh (l.get i)) hBody' (data (l.get i)) (by have h:=(hCapV (l.get i)).1;grind)).1
   have hh0:0≤hh (l.get i):=Std.le_trans (hi.1 (dir (l.get i))) hi.2
   have hx':CapHeight ν β (dir (l.get i)) (hh (l.get i)) x:=by rw[hCapEq];exact hx
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:K)≤3*r+3 by grind) hh0
   exact ⟨hx'.1,Std.le_trans hx'.2 (by grind)⟩
 · intro i
   have hL: (tests i).length≤(grid (l.get i)).length:=by unfold tests;rw[List.length_map];exact List.length_filter_le _ _
   exact Std.le_trans (nat_le (K:=K) hL) (hGrid (l.get i))
 · intro i T hT
   obtain ⟨z,hz,hSub,hEq⟩:=hTestProp i T hT
   rw[hEq]
   unfold Test TestBody
   exact M.trans_valid _ _ (M.dilate_valid _ _ (by grind) (shape_valid M ν β (g (l.get i)) hBody'))
 · intro i T hT x hx
   obtain ⟨z,hz,hSub,hEq⟩:=hTestProp i T hT
   rw[hEq] at hx
   exact hSub x hx
 · intro i T hT
   obtain ⟨z,hz,hSub,hEq⟩:=hTestProp i T hT
   rw[hEq]
   exact hTest (l.get i) z
 · intro u a hlo hhi
   let i:I:=⟨(u,a),hlo,hhi⟩
   obtain ⟨j,hj,z,hz,hBigC,hTestC⟩:=hCover i
   obtain ⟨k,hk⟩:=List.mem_iff_get.mp hj
   subst j
   have hT:∀x,Test (l.get k) z x→A0 x:=by
     intro x hx
     have h:=hTestC x hx
     rw[hCapEq i] at h
     exact h.1
   have hMem:Test (l.get k) z∈tests k:=by
     unfold tests
     apply List.mem_map.mpr
     exact ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true hT⟩,rfl⟩
   refine ⟨k,Test (l.get k) z,hMem,?_,?_⟩
   · intro x hx
     have h:=hTestC x hx
     rw[hCapEq i] at h
     exact h
   · intro x hx
     have h:CapHeight ν β (dir i) (hh i) x:=by rw[hCapEq];exact hx
     have hB:=hBigC x h
     exact hB
 · intro i
   change big i=Capped A0 (l.get i).val.1 ((3*r+3)*hh (l.get i)+dot (l.get i).val.1 (p (l.get i).val.1))
   unfold big CapHeight
   rw[hBodyEq]
   funext x;apply propext
   unfold Capped height ν β dir extendNormals extendOffsets
   grind
 · intro i
   exact hp (l.get i).val.1
 · intro i
   unfold hh
   grind
 · intro i T hT
   change T∈tests i at hT
   obtain ⟨z,hz,hSub,hEq⟩:=hTestProp i T hT
   have hg0:Body ν β (g (l.get i)):= (centroid_cap_outline M ν β (dir (l.get i)) (hh (l.get i)) hBody' (data (l.get i)) (by have h:=(hCapV (l.get i)).1;grind)).1.1
   rw[hEq]
   exact ⟨z.val,test_body_center_symmetry ν β (g (l.get i)) z.val hg0⟩
end R141GeneralCapFamilies
#print axioms R141GeneralCapFamilies.general_scale_family_with_metadata

