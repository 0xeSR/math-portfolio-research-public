import R141CapTranslateGrid
namespace R141GreedyCapPacking
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem conv_r141_sum {n:Nat}(f:Fin n→Nat→K)(a:Fin n→K)(h:∀i,Conv (f i) (a i)):
 Conv (fun k=>R141Polar.sumV (fun i=>f i k)) (R141Polar.sumV a):=by
 induction n with
 |zero=>exact conv_const 0
 |succ n ih=>
   simp only[R141Polar.sumV]
   exact conv_add _ _ _ _ (ih (fun i=>f i.castSucc) (fun i=>a i.castSucc) (fun i=>h i.castSucc)) (h (Fin.last n))
theorem conv_dot_fixed {n:Nat}(u:V (K:=K) n)(f:Nat→V (K:=K) n)(a:V (K:=K) n)
 (h:∀i,Conv (fun k=>f k i) (a i)):
 Conv (fun k=>dot u (f k)) (dot u a):=by
 unfold dot
 exact conv_r141_sum (fun i k=>u i*f k i) (fun i=>u i*a i) (fun i=>conv_mul (fun _=>u i) _ _ _ (conv_const _) (h i))
theorem shape_bound {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d)(R:K)
 (hBody:Box R (Body normal off))(hg:Body normal off g):
 Box (2*R) (Shape normal off g):=by
 intro v hv i
 have h1:=hBody (add g v) ((shape_actual_symmetry normal off g v).mp hv).1 i
 have h2:=hBody g hg i
 unfold add Bound at *
 grind
theorem shape_seq_closed {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d)(f:Nat→V (K:=K) d)(a:V (K:=K) d)
 (hf:∀k,Shape normal off g (f k))(h:∀i,Conv (fun k=>f k i) (a i)):
 Shape normal off g a:=by
 intro j
 have hd:=conv_dot_fixed (normal j) f a h
 exact ⟨conv_le (fun _=> -height (normal j) (off j) g) _ _ _ (conv_const _) hd (fun k=>(hf k j).1),
   conv_le _ (fun _=>height (normal j) (off j) g) _ _ hd (conv_const _) (fun k=>(hf k j).2)⟩
theorem dot_bound_box {d:Nat}(A:V (K:=K) d→Prop)(R:K)(hR:0≤R)(hA:Box R A)(u:V (K:=K) d):
 ∃M:K,∀x,A x→dot u x≤M:=by
 refine ⟨R*R141Polar.sumV (fun i=>mag (u i)),?_⟩
 intro x hx
 unfold dot
 have hp:=R141Packing.sum_le (fun i=>u i*x i) (fun i=>R*mag (u i)) (fun i=>by
   have hP:=bound_product _ _ _ _ (mag_nonneg (u i)) hR (mag_bound _) (hA x hx i)
   have h:=hP.2;grind)
 rwa[R141Polar.sumV_scale] at hp
theorem shape_support_max {A:Type}{d:Nat}(sup:SupExists (K:=K))(normal:A→V (K:=K) d)(off:A→K)(g u:V (K:=K) d)
 (R:K)(hR:0≤R)(hBody:Box R (Body normal off))(hg:Body normal off g):
 ∃p,Shape normal off g p∧∀v,Shape normal off g v→dot u v≤dot u p:=by
 classical
 let S:=Shape normal off g
 have h0:S zeroV:=by
   apply (shape_actual_symmetry normal off g zeroV).mpr
   have he:add g zeroV=g:=by funext i;unfold add zeroV;grind
   have he2:sub g zeroV=g:=by funext i;unfold sub zeroV;grind
   exact ⟨by rwa[he],by rwa[he2]⟩
 let U:K→Prop:=fun t=>∃v,S v∧dot u v=t
 have hNe:∃x,U x:=⟨dot u zeroV,zeroV,h0,rfl⟩
 have hS:Box (2*R) S:=shape_bound normal off g R hBody hg
 obtain ⟨M,hM⟩:=dot_bound_box S (2*R) (by grind) hS u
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
 obtain ⟨p,φ,hφ,hp⟩:=vector_bw (fun i n=>f n i) (2*R) (by grind)
   (fun i n=>hS (f n) (hF n).1 i) (scalar_bw_from_sup sup)
 have hpS:=shape_seq_closed normal off g (fun n=>f (φ n)) p (fun n=>(hF (φ n)).1) hp
 have hD:=conv_dot_fixed u (fun n=>f (φ n)) p hp
 have hda:=conv_subseq _ _ hDot φ hφ
 have hEq:=conv_unique _ _ _ hD hda
 exact ⟨p,hpS,fun v hv=>by rw[hEq];exact ha _ ⟨v,hv,rfl⟩⟩
end R141GreedyCapPacking
#print axioms R141GreedyCapPacking.shape_support_max
namespace R141GreedyCapPacking
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def TestBody {A:Type}{d:Nat}(normal:A→V (K:=K) d)(off:A→K)(h z:V (K:=K) d):V (K:=K) d→Prop:=
 TransSet z (DilSet (12:K)⁻¹ (Shape normal off h))
theorem test_body_from_intersection_grid {A:Type}{d:Nat}(sup:SupExists (K:=K))(normal:A→V (K:=K) d)(off:A→K)
 (g h:V (K:=K) d)(hg:Body normal off g)(hh:Body normal off h)
 (u v:V (K:=K) d)(hu:Shape normal off g u)(hv:Shape normal off h v)
 (hx:add g (scale (2:K)⁻¹ u)=add h (scale (2:K)⁻¹ v))
 (R:K)(hR:0≤R)(hBox:Box R (Body normal off))(a:A)(c:K)(hc:height (normal a) (off a) g≤c)
 (grid:List {z:V (K:=K) d // TransSet h (DilSet 4 (Shape normal off h)) z})
 (hGrid:∀x,TransSet h (DilSet 4 (Shape normal off h)) x→∃z,z∈grid∧∃q,Shape normal off h q∧z.val=add x (scale (12:K)⁻¹ q)):
 ∃z,z∈grid∧∀x,TestBody normal off h z.val x→CapHeight normal off a c x:=by
 obtain ⟨p,hp,hMax⟩:=shape_support_max sup normal off g (normal a) R hR hBox hg
 have hRel:=intersecting_half_shape normal off g h u v hg hh hu hv hx
 let target:=sub g (scale (2:K)⁻¹ p)
 have hOut:Outlined normal off h 4 target:=test_body_center_bound normal off g h p hp hh (fun a=>(hRel.1 a).1) hRel.2
 have hT:=outlined_in_dilate normal off h target 4 (by grind) hOut
 obtain ⟨z,hz,q,hq,hzEq⟩:=hGrid target hT
 refine ⟨z,hz,?_⟩
 intro x hx
 obtain ⟨w,⟨v',hv',rfl⟩,rfl⟩:=hx
 exact test_grid_twelfth normal off g h p q z.val v' hp hq hv'
    (fun a=>(hRel.1 a).2) hzEq a hMax c hc
end R141GreedyCapPacking
#print axioms R141GreedyCapPacking.test_body_from_intersection_grid
namespace R141GreedyCapPacking
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem disjointList_subset {I X:Type}(D C:I→X→Prop)(l:List I)(h:DisjointList D l)(hsub:∀i x,C i x→D i x):
 DisjointList C l:=by
 induction l with
 |nil=>trivial
 |cons i l ih=>
   refine ⟨?_,ih h.2⟩
   intro x hx hxU
   obtain ⟨j,hj,hC⟩:=(unionList_mem C l x).mp hxU
   exact h.1 x (hsub i x hx) ((unionList_mem D l x).mpr ⟨j,hj,hsub j x hC⟩)
theorem full_cap_net_given_center_outline {A I:Type}{d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)
 (normal:A→V (K:=K) d)(off:A→K)(hBody:M.valid (Body normal off))(R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (a:I→A)(h:I→K)(g:I→V (K:=K) d)(p:I→V (K:=K) d)(r slo shi:K)(hr:0<r)(hslo:0<slo)
 (hCenter:∀i,CapHeight normal off (a i) (h i) (g i))
 (hOutline:∀i y,CapHeight normal off (a i) (h i) y→Outlined normal off (g i) r y)
 (hCapVol:∀i,slo≤M.vol (CapHeight normal off (a i) (h i))∧M.vol (CapHeight normal off (a i) (h i))≤shi)
 (hSupport:∀i,Body normal off (p i)∧height (normal (a i)) (off (a i)) (p i)=0):
 ∃l:List I,∃grid:(j:I)→List {z:V (K:=K) d // TransSet (g j) (DilSet 4 (Shape normal off (g j))) z},
 let ell:=power (2:K)⁻¹ d*(slo/power r d)
 DisjointList (fun i x=>HalfShape normal off (g i) x∧CapHeight normal off (a i) (h i) x) l∧
 (∀j,j∈l→ell≤2*M.vol (fun x=>HalfShape normal off (g j) x∧CapHeight normal off (a j) (h j) x))∧
 (∀j,j∈l→M.vol (CapHeight normal off (a j) ((3*r+3)*h j))≤power (3*r+3) d*shi)∧
 (∀j,((grid j).length:K)≤power (97:K) d)∧
 (∀j z,power (12:K)⁻¹ d*ell≤M.vol (TestBody normal off (g j) z))∧
 (∀i,∃j,j∈l∧∃z,z∈grid j∧
    (∀y,CapHeight normal off (a i) (h i) y→CapHeight normal off (a j) ((3*r+3)*h j) y)∧
    (∀x,TestBody normal off (g j) z.val x→CapHeight normal off (a i) (h i) x)):=by
 classical
 let ell:=power (2:K)⁻¹ d*(slo/power r d)
 have hHalf:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hRpow:=power_positive r hr d
 have hEll:0<ell:=by
   have h1:=power_positive ((2:K)⁻¹) hHalf d
   have h2:=OrderedRing.mul_pos hslo (Field.IsOrdered.inv_pos_iff.mpr hRpow)
   unfold ell;have h3:=OrderedRing.mul_pos h1 h2;grind
 have hHalfVol:∀i,M.valid (HalfShape normal off (g i))∧ell≤M.vol (HalfShape normal off (g i)):=fun i=>
   half_shape_volume_from_cap M normal off hBody (a i) (g i) (h i) r slo hr hslo (hOutline i) (hCapVol i).1
 obtain ⟨l,hDis,hL,hCover⟩:=finite_greedy_packing sup M (Body normal off) hBody (fun i=>HalfShape normal off (g i))
   (fun i=>(hHalfVol i).1) (fun i=>half_shape_subset normal off (g i) (hCenter i).1) ell hEll (fun i=>(hHalfVol i).2)
 have hSV:∀i,M.valid (Shape normal off (g i)):=fun i=>shape_valid M normal off (g i) hBody
 have hShape:∀i,ell≤M.vol (Shape normal off (g i)):=by
   intro i
   let S:=Shape normal off (g i)
   have hD:=M.dilate_valid (2:K)⁻¹ S (Std.le_of_lt hHalf) (hSV i)
   have hV:=M.trans (g i) _ hD
   have hh:=M.dilate (2:K)⁻¹ S (Std.le_of_lt hHalf) (hSV i)
   have h1:ell≤power (2:K)⁻¹ d*M.vol S:=by
     have h:= (hHalfVol i).2
     unfold HalfShape at h
     rw[hV,hh] at h
     exact h
   have hP:=power_monotone ((2:K)⁻¹) 1 (Std.le_of_lt hHalf) (by have hc:2*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind);grind) d
   rw[power_one] at hP
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hP (M.nonneg S (hSV i))
   change ell≤M.vol S
   grind
 have hGrids:∀j,∃l:List {z:V (K:=K) d // TransSet (g j) (DilSet 4 (Shape normal off (g j))) z},
    (l.length:K)≤power (97:K) d∧
    ∀x,TransSet (g j) (DilSet 4 (Shape normal off (g j))) x→∃z,z∈l∧∃v,Shape normal off (g j) v∧z.val=add x (scale (12:K)⁻¹ v):=fun j=>
   translate_grid_97 sup M (Shape normal off (g j)) (g j) (hSV j) (shape_symmetric normal off (g j))
     (shape_convex normal off (g j)) (by have h:=hShape j;grind)
 let grid:=fun j=>Classical.choose (hGrids j)
 have hGrid:=fun j=>Classical.choose_spec (hGrids j)
 refine ⟨l,grid,?_,?_,?_,?_,?_,?_⟩
 · exact disjointList_subset _ _ l hDis (fun i x hx=>hx.1)
 · intro j hj
   have h1:=(half_shape_cap_part M normal off hBody (a j) (g j) (h j) (hCenter j)).2
   have h2:=(hHalfVol j).2
   grind
 · intro j hj
   let u:=normal (a j)
   let b:=off (a j)
   let lam:=3*r+3
   have hLam:1≤lam:=by unfold lam;grind
   have hp:=hSupport j
   have hpDot:dot u (p j)= -b:=by have hh:=hp.2;unfold height u b at *;grind
   have he:CapHeight normal off (a j) (h j)=Capped (Body normal off) u (h j-b):=by
     funext x;apply propext;unfold CapHeight Capped height u b;grind
   have he2:CapHeight normal off (a j) (lam*h j)=Capped (Body normal off) u (dot u (p j)+lam*((h j-b)-dot u (p j))):=by
     rw[hpDot]
     funext x;apply propext;unfold CapHeight Capped height u b;grind
   have hV:=cap_enlargement_volume M (Body normal off) (body_convex normal off) hBody (p j) u hp.1 (h j-b) lam hLam
   rw[←he,←he2] at hV
   have hP:0≤power lam d:=Std.le_of_lt (power_positive lam (by grind) d)
   have hMul:=OrderedRing.mul_le_mul_of_nonneg_left (hCapVol j).2 hP
   change M.vol (CapHeight normal off (a j) (lam*h j))≤power lam d*shi
   grind
 · intro j
   exact (hGrid j).1
 · intro j z
   let S:=Shape normal off (g j)
   have h12:0<(12:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hD:=M.dilate_valid _ S (Std.le_of_lt h12) (hSV j)
   unfold TestBody
   change power (12:K)⁻¹ d*ell≤M.vol (TransSet z (DilSet (12:K)⁻¹ S))
   rw[M.trans z _ hD,M.dilate _ S (Std.le_of_lt h12) (hSV j)]
   exact OrderedRing.mul_le_mul_of_nonneg_left (hShape j) (Std.le_of_lt (power_positive _ h12 d))
 · intro i
   obtain ⟨j,hj,x,hXi,hXj⟩:=hCover i
   obtain ⟨v,⟨u,hu,rfl⟩,hx⟩:=hXi
   obtain ⟨w,⟨z,hz,rfl⟩,hx'⟩:=hXj
   have he:add (g i) (scale (2:K)⁻¹ u)=add (g j) (scale (2:K)⁻¹ z):=hx.symm.trans hx'
   obtain ⟨q,hq,hTest⟩:=test_body_from_intersection_grid sup normal off (g i) (g j) (hCenter i).1 (hCenter j).1 u z hu hz he R hR hBox (a i) (h i) (hCenter i).2 (grid j) (hGrid j).2
   refine ⟨j,hj,q,hq,?_,hTest⟩
   intro y hy
   exact ⟨hy.1,cap_cover_from_intersection normal off (g i) (g j) u z y (hCenter i).1 (hCenter j).1 hu hz he r (by grind) (hOutline i y hy) (a j) (h j) (hCenter j).2⟩
end R141GreedyCapPacking
#print axioms R141GreedyCapPacking.full_cap_net_given_center_outline

