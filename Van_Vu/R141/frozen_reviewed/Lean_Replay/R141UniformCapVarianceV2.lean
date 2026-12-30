
import R141ReachableMarkBounds
namespace R141UniformCapVarianceV2
open Lean.Grind SmartRealCompactness SmartSupConvolution R141PoissonSeries R141Determinant R141PoissonAnalytic R141Polar R141Packing R141Admissible R141HullLocalization R141HullContinuity R141FiniteHullSeparation R141AffineFrame R141WetUpper R141GreedyCapPacking R141RobustHullCells R141CapNet R141AffineVarianceCells R141CentroidOutline R141PolarGeometry R141CapVarianceCells R141ReachableMarkBounds R141PoissonMarked R141MarkedEmptiness R141MarkedOccupancy
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem forbidden_cap_subset {d:Nat}(A:V (K:=K) d→Prop)(u g:V (K:=K) d)(a r:K)(hr:0<r)(hg:dot u g≤a)(F:Frame (K:=K) d):
 ∀x,forbiddenLow A u (dot u g-(2*r)*lOne (localNormal F u)) x→Capped A u a x:=by
 intro x hx
 have hL:0≤lOne (localNormal F u):=by unfold lOne;exact R141CapSupport.nonneg_sum _ (fun i=>mag_nonneg _)
 have hN:=OrderedRing.mul_nonneg (show 0≤2*r by grind) hL
 exact ⟨hx.1,by have h:=hx.2;grind⟩
theorem forbidden_valid {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hA:M.valid A)(u:V (K:=K) d)(l:K):
 M.valid (forbiddenLow A u l):=by
 have h:=M.diff_valid A (Capped A (neg u) (-l)) hA (M.cap_valid A hA (neg u) (-l))
 have he:(fun x=>A x∧¬Capped A (neg u) (-l) x)=forbiddenLow A u l:=by
   funext x;apply propext
   unfold Capped forbiddenLow
   have hd:dot (neg u) x= -dot u x:=by rw[dot_comm,dot_neg,dot_comm x u]
   rw[hd]
   grind
 rwa[he] at h
set_option maxHeartbeats 1200000 in
theorem half_cell_net_variance {A:Type}{d n:Nat}(sup:SupExists (K:=K))(hd:0<d)
 (M:AffineVolumeModel d K)(L:LinearVolume M)(normal:A→V (K:=K) d)(off:A→K)
 (hA:M.valid (Body normal off))(R:K)(hR:0≤R)(hBox:Box R (Body normal off))
 (u:Fin n→V (K:=K) d)(a:Fin n→K)(t:K)(ht:0<t)
 (hCap:∀i,t/2≤M.vol (Capped (Body normal off) (u i) (a i))∧M.vol (Capped (Body normal off) (u i) (a i))≤t)
 (D:∀i,VolumeCentroid M (Body (capNorm normal (u i)) (capOff off (a i))))
 (δ:Fin n→K)(hδ:∀i,0<δ i)(hInner:∀i,ContainsBox (δ i) (capShape normal off (u i) (a i) (centroid (D i))))
 (hDis:∀i j,i≠j→∀x,(HalfShape normal off (centroid (D i)) x∧Capped (Body normal off) (u i) (a i) x)→
       ¬(HalfShape normal off (centroid (D j)) x∧Capped (Body normal off) (u j) (a j) x)):
 let g:=fun i=>centroid (D i)
 let k:=power (2:K)⁻¹ d
 let r:=k/32
 let e:=r/(4*((d:K)+1))
 let f:=((2:K)*(power (2*k⁻¹) d*power (2*coeffBound d) d))⁻¹
 ∃F:Fin n→Frame (K:=K) d,
 0<r∧0<e∧e≤r∧2*(d:K)*e<r∧0<f∧
 (∀i, f*t≤L.factor (F i))∧
 (∀i j,M.valid (oldAxisCells (F i) (g i) r e j)∧f*t*power (2*e) d≤M.vol (oldAxisCells (F i) (g i) r e j)∧(∀x,oldAxisCells (F i) (g i) r e j x→Body normal off x))∧
 (∀i,let U:=Located (F i) (g i) (Cell (lowCorner (localNormal (F i) (u i)) (8*r)) e)
  M.valid U∧f*t*power (2*e) d≤M.vol U∧(∀x,U x→Body normal off x))∧
 (∀i j,i≠j→∀x,Located (F i) (g i) (Cell (lowCorner (localNormal (F i) (u i)) (8*r)) e) x→
    ¬Located (F j) (g j) (Cell (lowCorner (localNormal (F j) (u j)) (8*r)) e) x)∧
 (∀i,let B:=forbiddenLow (Body normal off) (u i) (dot (u i) (g i)-(2*r)*lOne (localNormal (F i) (u i)))
  M.valid B∧M.vol B≤t):=by
 dsimp
 classical
 let g:=fun i=>centroid (D i)
 let k:K:=power (2:K)⁻¹ d
 let r:K:=k/32
 let e:K:=r/(4*((d:K)+1))
 let H:K:=power (2*k⁻¹) d*power (2*coeffBound d) d
 let f:K:=((2:K)*H)⁻¹
 have hk:0<k:=R141PoissonAnalytic.power_positive _ (by grind) _
 have hr:0<r:=by unfold r;have h:=OrderedRing.mul_pos hk (Field.IsOrdered.inv_pos_iff.mpr (show (0:K)<32 by grind));grind
 have hdK:0<(d:K):=by cases d with |zero=>omega |succ d=>exact cast_succ_positive _
 have hD:0<4*((d:K)+1):=by grind
 have he:0<e:=by unfold e;have h:=OrderedRing.mul_pos hr (Field.IsOrdered.inv_pos_iff.mpr hD);grind
 have hEeq:e*(4*((d:K)+1))=r:=by unfold e;have h:=Field.mul_inv_cancel (show 4*((d:K)+1)≠0 by grind);grind
 have her:e≤r:=by
   have h:=OrderedRing.mul_le_mul_of_nonneg_right (show 1≤4*((d:K)+1) by grind) (Std.le_of_lt he)
   grind
 have hSmall:2*(d:K)*e<r:=by
   have h:=OrderedRing.mul_lt_mul_of_pos_right (show 2*(d:K)<4*((d:K)+1) by grind) he
   grind
 have h1:=R141PoissonAnalytic.power_positive (2*k⁻¹) (OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hk)) d
 have h2:=R141PoissonAnalytic.power_positive (2*coeffBound (K:=K) d) (OrderedRing.mul_pos (by grind) (coeff_positive d)) d
 have hH:0<H:=OrderedRing.mul_pos h1 h2
 have hf:0<f:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (by grind) hH)
 have ht2:0<t/2:=by grind
 have hFrame:=fun i=>cap_centroid_variance_cells sup hd M L normal off hA R hR hBox (u i) (a i) (t/2) ht2 (hCap i).1 (D i) (δ i) (hδ i) (hInner i)
 let F:=fun i=>Classical.choose (hFrame i)
 have hF:=fun i=>Classical.choose_spec (hFrame i)
 have hFactor:∀i,f*t≤L.factor (F i):=by
   intro i
   have h: t/2*H⁻¹≤L.factor (F i):=(hF i).2.2.2.2.2.2.2
   have he:f*t=t/2*H⁻¹:=by
     have h1:=Field.mul_inv_cancel (show H≠0 by grind)
     have h2:=Field.mul_inv_cancel (show (2:K)*H≠0 by grind)
     unfold f
     grind
   rw[he];exact h
 have hCells:∀i c,Cube (8*r) c→∀x,Located (F i) (g i) (Cell c e) x→HalfShape normal off (g i) x∧Capped (Body normal off) (u i) (a i) x:=
    fun i=>(hF i).2.2.2.2.2.1
 have hMass:∀i c,M.valid (Located (F i) (g i) (Cell c e))∧f*t*power (2*e) d≤M.vol (Located (F i) (g i) (Cell c e)):=by
   intro i c
   have h: M.valid (Located (F i) (g i) (Cell c e))∧M.vol (Located (F i) (g i) (Cell c e))=L.factor (F i)*power (2*e) d:=(hF i).2.2.2.2.2.2.1 c
   exact ⟨h.1,by rw[h.2];exact OrderedRing.mul_le_mul_of_nonneg_right (hFactor i) (Std.le_of_lt (R141PoissonAnalytic.power_positive _ (OrderedRing.mul_pos (by grind) he) _))⟩
 refine ⟨F,hr,he,her,hSmall,hf,hFactor,?_,?_,?_,?_⟩
 · intro i j;refine Fin.addCases ?_ ?_ j
   · intro j;unfold oldAxisCells;rw[Fin.addCases_left]
     refine ⟨(hMass i _).1,(hMass i _).2,?_⟩
     intro x hx
     have hC:Cube (8*r) (scale r (unitV j)):=by
       intro l;have h:=(axis_center_cube j r (by grind)).1 l;unfold Bound at *;grind
     exact (hCells i _ hC x hx).2.1
   · intro j;unfold oldAxisCells;rw[Fin.addCases_right]
     refine ⟨(hMass i _).1,(hMass i _).2,?_⟩
     intro x hx
     have hC:Cube (8*r) (scale (-r) (unitV j)):=by
       intro l;have h:=(axis_center_cube j r (by grind)).2 l;unfold Bound at *;grind
     exact (hCells i _ hC x hx).2.1
 · intro i
   refine ⟨(hMass i _).1,(hMass i _).2,?_⟩
   intro x hx
   exact (hCells i _ (corner_cube _ _ (by grind)) x hx).2.1
 · intro i j hij x hx hY
   exact hDis i j hij x (hCells i _ (corner_cube _ _ (by grind)) x hx) (hCells j _ (corner_cube _ _ (by grind)) x hY)
 · intro i
   let B:=forbiddenLow (Body normal off) (u i) (dot (u i) (g i)-(2*r)*lOne (localNormal (F i) (u i)))
   have hB:=forbidden_valid M (Body normal off) hA (u i) (dot (u i) (g i)-(2*r)*lOne (localNormal (F i) (u i)))
   have hgc:Capped (Body normal off) (u i) (a i) (g i):=(hF i).1
   have hSub:=forbidden_cap_subset (Body normal off) (u i) (g i) (a i) r hr hgc.2 (F i)
   exact ⟨hB,Std.le_trans (M.mono _ _ hB (M.cap_valid _ hA _ _) hSub) (hCap i).2⟩
end R141UniformCapVarianceV2
#print axioms R141UniformCapVarianceV2.half_cell_net_variance

