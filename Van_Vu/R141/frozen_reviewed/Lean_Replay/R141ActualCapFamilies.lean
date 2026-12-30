import R141CentroidOutline
import R141ActualScaleCount
import R141FlattenScaleNet
namespace R141ActualCapFamilies
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141L2 R141HullLocalization R141HullContinuity R141AffineFrame R141WetUpper R141GreedyCapPacking R141CapNet R141CentroidOutline R141PolarGeometry R141CapCutVolume R141ScaleLocalization R141ActualScaleCount R141FlattenScaleNet SmartMatrixLimit SmartCompactSequence KenyonRealRootStability
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem body_seq_closed {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(f:Nat→V (K:=K) d)(a:V (K:=K) d)
 (hf:∀k,Body normal off (f k))(h:∀i,Conv (fun k=>f k i) (a i)):Body normal off a:=by
 intro j
 have hD:=conv_dot_fixed (normal j) f a h
 have hc:=conv_add (fun _=>off j) _ _ _ (conv_const _) hD
 exact conv_le (fun _=>0) _ _ _ (conv_const _) hc (fun k=>hf k j)
theorem body_support_max (sup:SupExists (K:=K)){A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g u:V (K:=K) d)
 (R:K)(hR:0≤R)(hBody:Box R (Body normal off))(hg:Body normal off g):
 ∃p,Body normal off p∧∀v,Body normal off v→dot u v≤dot u p:=by
 classical
 let S:=Body normal off
 let U:K→Prop:=fun t=>∃v,S v∧dot u v=t
 have hNe:∃x,U x:=⟨dot u g,g,hg,rfl⟩
 obtain ⟨M,hM⟩:=dot_bound_box S R hR hBody u
 have hB:∃M,∀t,U t→t≤M:=⟨M,by intro t ht;obtain ⟨v,hv,rfl⟩:=ht;exact hM v hv⟩
 obtain ⟨a,ha,hNear⟩:=sup U hNe hB
 let e:=fun n:Nat=>((n+1:Nat):K)⁻¹
 have he:∀n,0<e n:=fun n=>Field.IsOrdered.inv_pos_iff.mpr (cast_succ_positive n)
 have hSeq:∀n,∃v,S v∧a-e n≤dot u v:=by
   intro n
   obtain ⟨t,ht,hT⟩:=hNear (e n) (he n)
   obtain ⟨v,hv,heq⟩:=ht
   exact ⟨v,hv,by rwa[heq]⟩
 let f:=fun n=>Classical.choose (hSeq n)
 have hF:∀n,S (f n)∧a-e n≤dot u (f n):=fun n=>Classical.choose_spec (hSeq n)
 have hDot:Conv (fun n=>dot u (f n)) a:=by
   apply conv_by_bound _ e a (reciprocal_null sup)
   intro n
   have hUp:=ha (dot u (f n)) ⟨f n,(hF n).1,rfl⟩
   have hLo:=(hF n).2
   unfold Bound;grind
 obtain ⟨p,φ,hφ,hp⟩:=vector_bw (fun i n=>f n i) R hR
   (fun i n=>hBody (f n) (hF n).1 i) (scalar_bw_from_sup sup)
 have hpS:=body_seq_closed normal off (fun n=>f (φ n)) p (fun n=>(hF (φ n)).1) hp
 have hD:=conv_dot_fixed u (fun n=>f (φ n)) p hp
 have hda:=conv_subseq _ _ hDot φ hφ
 have hEq:=conv_unique _ _ _ hD hda
 exact ⟨p,hpS,fun v hv=>by rw[hEq];exact ha _ ⟨v,hv,rfl⟩⟩
theorem body_support_min (sup:SupExists (K:=K)){A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g u:V (K:=K) d)
 (R:K)(hR:0≤R)(hBody:Box R (Body normal off))(hg:Body normal off g):
 ∃p,Body normal off p∧∀v,Body normal off v→dot u p≤dot u v:=by
 obtain ⟨p,hp,hm⟩:=body_support_max sup normal off g (neg u) R hR hBody hg
 refine ⟨p,hp,?_⟩
 intro v hv
 have h:=hm v hv
 have he:∀x,dot (neg u) x= -(dot u x):=by
   intro x
   unfold dot neg
   have h:(fun i=>-(u i)*x i)=(fun i=>(-1:K)*(u i*x i)):=by funext i;grind
   rw[h,sumV_scale];grind
 rw[he,he] at h
 grind
def extendNormals {A:Type}{d:Nat}(normal:A→V (K:=K) d):Sum A (V (K:=K) d)→V (K:=K) d
 |Sum.inl a=>normal a
 |Sum.inr u=>u
def extendOffsets {A:Type}{d:Nat}(off:A→K)(p:V (K:=K) d→V (K:=K) d):Sum A (V (K:=K) d)→K
 |Sum.inl a=>off a
 |Sum.inr u=> -(dot u (p u))
theorem extended_body_equal {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(p:V (K:=K) d→V (K:=K) d)
 (hp:∀u x,Body normal off x→dot u (p u)≤dot u x):
 Body (extendNormals normal) (extendOffsets off p)=Body normal off:=by
 funext x;apply propext;constructor
 · intro h a;exact h (Sum.inl a)
 · intro hx z
   cases z with
   |inl a=>exact hx a
   |inr u=>
     have h:=hp u x hx
     unfold height extendNormals extendOffsets;grind
theorem extended_cap_equal {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(p:V (K:=K) d→V (K:=K) d)
 (hp:∀u x,Body normal off x→dot u (p u)≤dot u x)(u:V (K:=K) d)(a:K):
 CapHeight (extendNormals normal) (extendOffsets off p) (Sum.inr u) (a-dot u (p u))=Capped (Body normal off) u a:=by
 funext x;apply propext
 unfold CapHeight
 rw[extended_body_equal normal off p hp]
 unfold Capped height extendNormals extendOffsets
 grind
theorem shape_equal_of_body_equal {A B:Type}{d:Nat}(u:A→V (K:=K) d)(b:A→K)(v:B→V (K:=K) d)(c:B→K)
 (h:Body u b=Body v c)(g:V (K:=K) d):Shape u b g=Shape v c g:=by
 funext x;apply propext
 rw[shape_actual_symmetry,shape_actual_symmetry,h]
theorem disjointList_get {I X:Type}(D:I→X→Prop)(l:List I)(h:DisjointList D l):
 ∀i j:Fin l.length,i≠j→∀x,D (l.get i) x→¬D (l.get j) x:=by
 induction l with
 |nil=>intro i;exact Fin.elim0 i
 |cons a l ih=>
   intro i j hij x hi hj
   refine Fin.cases (motive:=fun i=>i≠j→D ((a::l).get i) x→False) ?_ ?_ i hij hi
   · intro hne h0
     refine Fin.cases (motive:=fun j=>(0:Fin (l.length+1))≠j→D ((a::l).get j) x→False) ?_ ?_ j hne hj
     · intro hne _;exact hne rfl
     · intro k hk hK
       have hMem:l.get k∈l:=List.get_mem l k
       exact h.1 x h0 ((unionList_mem D l x).mpr ⟨l.get k,hMem,hK⟩)
   · intro ii hi0 hIi
     refine Fin.cases (motive:=fun j=>ii.succ≠j→D ((a::l).get j) x→False) ?_ ?_ j hi0 hj
     · intro _ h0
       exact h.1 x h0 ((unionList_mem D l x).mpr ⟨l.get ii,List.get_mem l ii,hIi⟩)
     · intro jj hne hJj
       exact ih h.2 ii jj (fun hEq=>hne (congrArg Fin.succ hEq)) x hIi hJj
structure ActualScaleFamily {A:Type}{d:Nat}(M:AffineVolumeModel d K)(normal:A→V (K:=K) d)(off:A→K)(s:K) where
 m:Nat
 u:Fin m→V (K:=K) d
 a:Fin m→K
 cent:∀i,VolumeCentroid M (Capped (Body normal off) (u i) (a i))
 big:Fin m→V (K:=K) d→Prop
 tests:Fin m→List (V (K:=K) d→Prop)
 nonzero:∀i,∃j,u i j≠0
 cap_mass:∀i,s/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤s
 half_disjoint:∀i j,i≠j→∀x,(HalfShape normal off (centroid (cent i)) x∧Capped (Body normal off) (u i) (a i) x)→
   ¬(HalfShape normal off (centroid (cent j)) x∧Capped (Body normal off) (u j) (a j) x)
 half_mass:∀i,let r:=2*(power (2:K)⁻¹ d)⁻¹
   power (2:K)⁻¹ d*((s/2)/power r d)≤2*M.vol (fun x=>HalfShape normal off (centroid (cent i)) x∧Capped (Body normal off) (u i) (a i) x)
 big_valid:∀i,M.valid (big i)
 big_sub:∀i x,big i x→Body normal off x
 big_mass:∀i,let r:=2*(power (2:K)⁻¹ d)⁻¹
   M.vol (big i)≤power (3*r+3) d*s
 big_original:∀i x,Capped (Body normal off) (u i) (a i) x→big i x
 test_count:∀i,((tests i).length:K)≤power (97:K) d
 test_valid:∀i T,T∈tests i→M.valid T
 test_sub:∀i T,T∈tests i→∀x,T x→Body normal off x
 test_mass:∀i T,T∈tests i→let r:=2*(power (2:K)⁻¹ d)⁻¹
   power (12:K)⁻¹ d*(power (2:K)⁻¹ d*((s/2)/power r d))≤M.vol T
 cover:∀u a,s/2≤M.vol (Capped (Body normal off) u a)→M.vol (Capped (Body normal off) u a)≤s→
   ∃i,∃T,T∈tests i∧(∀x,T x→Capped (Body normal off) u a x)∧(∀x,Capped (Body normal off) u a x→big i x)
theorem nonzero_cap_normal {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(u:V (K:=K) d)(a s:K)
 (hAv:M.valid A)(hs:0<s)(hsA:s<M.vol A)(hCap:s/2≤M.vol (Capped A u a)∧M.vol (Capped A u a)≤s):
 ∃j,u j≠0:=by
 apply Classical.byContradiction
 intro hn
 have hu:u=zeroV:=by
   funext j
   by_cases h:u j=0
   · exact h
   · exact False.elim (hn ⟨j,h⟩)
 subst u
 have hzero:∀y:V (K:=K) d,dot zeroV y=0:=by
   intro y;rw[dot_comm];unfold dot zeroV
   have h:(fun i=>y i*(0:K))=(fun _=>0):=by funext i;grind
   rw[h,sum_zero]
 by_cases ha:0≤a
 · have hEq:Capped A zeroV a=A:=by funext x;apply propext;unfold Capped;rw[hzero];exact ⟨fun h=>h.1,fun h=>⟨h,ha⟩⟩
   rw[hEq] at hCap
   grind
 · have hEq:Capped A zeroV a=(fun _=>False):=by funext x;apply propext;unfold Capped;rw[hzero];grind
   have hE:(fun x=>A x∧¬A x)=(fun _=>False):=by funext x;apply propext;grind
   have hV:=M.diff A A hAv hAv (fun _ hx=>hx)
   rw[hE] at hV
   rw[hEq,hV] at hCap
   grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem centroid_transport {d:Nat}(M:AffineVolumeModel d K)(A B:V (K:=K) d→Prop)(h:A=B)(D:VolumeCentroid M B):
 centroid (cast (congrArg (VolumeCentroid M) h.symm) D) = centroid D := by cases h;rfl
theorem actual_scale_family_exists (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))(R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (x0:V (K:=K) d)(hx0:Body normal off x0)(s:K)(hs:0<s)(hsA:s<M.vol (Body normal off))
 (hCent:∀u a,0<M.vol (Capped (Body normal off) u a)→Nonempty (VolumeCentroid M (Capped (Body normal off) u a))):
 Nonempty (ActualScaleFamily M normal off s):=by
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
 refine ⟨⟨l.length,(fun i=>(l.get i).val.1),(fun i=>(l.get i).val.2),(fun i=>D (l.get i)),big,tests,?_,(fun i=>(l.get i).property),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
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
end R141ActualCapFamilies
#print axioms R141ActualCapFamilies.body_support_min
#print axioms R141ActualCapFamilies.extended_cap_equal

#print axioms R141ActualCapFamilies.disjointList_get

#print axioms R141ActualCapFamilies.actual_scale_family_exists

