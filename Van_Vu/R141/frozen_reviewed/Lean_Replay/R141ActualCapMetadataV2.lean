import R141ActualCapFamilies
import R141ActualScaleCount
import R141FlattenScaleNet
namespace R141ActualCapMetadataV2
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141CapCutVolume R141ScaleLocalization R141ActualScaleCount R141FlattenScaleNet SmartMatrixLimit SmartCompactSequence KenyonRealRootStability R141ActualCapFamilies
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem test_body_center_symmetry {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g z:V (K:=K) d)(hg:Body normal off g):
 TestBody normal off g z z∧∀v,TestBody normal off g z (add z v)→TestBody normal off g z (sub z v):=by
 constructor
 · have h0:Shape normal off g zeroV:=by
     apply (shape_actual_symmetry normal off g zeroV).mpr
     have e1:add g zeroV=g:=by funext i;unfold add zeroV;grind
     have e2:sub g zeroV=g:=by funext i;unfold sub zeroV;grind
     exact ⟨by rwa[e1],by rwa[e2]⟩
   refine ⟨zeroV,⟨zeroV,h0,?_⟩,?_⟩
   · funext i;unfold scale zeroV;grind
   · funext i;unfold add zeroV;grind
 · intro v hv
   obtain ⟨w,⟨y,hy,rfl⟩,hEq⟩:=hv
   have hV:v=scale (12:K)⁻¹ y:=by
     funext i
     have h:=congrArg (fun x:V (K:=K) d=>x i) hEq
     unfold add scale at h
     unfold scale
     grind
   refine ⟨scale (12:K)⁻¹ (neg y),⟨neg y,shape_symmetric normal off g y hy,rfl⟩,?_⟩
   rw[hV]
   funext i;unfold add sub scale neg;grind
theorem actual_scale_family_with_metadata (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))(R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (x0:V (K:=K) d)(hx0:Body normal off x0)(s:K)(hs:0<s)(hsA:s<M.vol (Body normal off))
 (hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a))):

 ∃F:ActualScaleFamily M normal off s,∃b:Fin F.m→K,∃p:Fin F.m→V (K:=K) d,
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
 let I:Type:={z:V (K:=K) d×K // s/2≤M.vol (Capped A0 z.1 z.2)∧M.vol (Capped A0 z.1 z.2)≤s}
 let dir:I→Sum A (V (K:=K) d):=fun i=>Sum.inr i.val.1
 let hh:=fun i:I=>i.val.2-dot i.val.1 (p i.val.1)
 have hCapEq:∀i:I,CapHeight ν β (dir i) (hh i)=Capped A0 i.val.1 i.val.2:=fun i=>extended_cap_equal normal off p (fun u=>(hp u).2) i.val.1 i.val.2
 let D:=fun i:I=>Classical.choice (hCent i.val.1 i.val.2 (Std.lt_of_lt_of_le (show 0<s/2 by grind) i.property.1))
 let data:=fun i:I=>cast (congrArg (VolumeCentroid M) (hCapEq i).symm) (D i)
 let g:=fun i:I=>centroid (data i)
 have hg:∀i,g i=centroid (D i):=by
   intro i
   exact centroid_transport M _ _ (hCapEq i) (D i)
 have hCapV:∀i:I,s/2≤M.vol (CapHeight ν β (dir i) (hh i))∧M.vol (CapHeight ν β (dir i) (hh i))≤s:=by intro i;rw[hCapEq];exact i.property
 have hpSup:∀i:I,Body ν β (p i.val.1)∧height (ν (dir i)) (β (dir i)) (p i.val.1)=0:=by
   intro i
   refine ⟨by rw[hBodyEq];exact (hp i.val.1).1,?_⟩
   unfold ν β dir extendNormals extendOffsets height
   grind
 obtain ⟨l,grid,hDis,hHalf,hBig,hGrid,hTest,hCover⟩:=full_cap_net_centroid sup M ν β hBody' R hR hBox' dir hh (fun i=>p i.val.1) (s/2) s (by grind) data hCapV hpSup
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
 refine ⟨⟨l.length,(fun i=>(l.get i).val.1),(fun i=>(l.get i).val.2),(fun i=>D (l.get i)),big,tests,?_,(fun i=>(l.get i).property),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
   (fun i=>(3*r+3)*hh (l.get i)+dot (l.get i).val.1 (p (l.get i).val.1)),
   (fun i=>p (l.get i).val.1),?_,?_,?_,?_⟩
 · intro i
   exact nonzero_cap_normal M A0 (l.get i).val.1 (l.get i).val.2 s hBody hs hsA (l.get i).property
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
end R141ActualCapMetadataV2
#print axioms R141ActualCapMetadataV2.actual_scale_family_with_metadata

