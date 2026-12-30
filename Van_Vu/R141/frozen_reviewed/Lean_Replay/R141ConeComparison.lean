
import R141PolarVolumeProduct
namespace R141AffineFrame
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem nat_ceiling_strict (sup:SupExists (K:=K))(a:K)(ha:0≤a):
 ∃n:Nat,a<(n:K)∧(n:K)≤a+1:=by
 obtain ⟨N,hN⟩:=arch_from_sup sup a
 induction N with
 |zero=>grind
 |succ n ih=>
   by_cases h:a<(n:K)
   · exact ih h
   · refine ⟨n+1,hN,?_⟩
     grind
theorem disjoint_of_nodup {I X:Type}(D:I→X→Prop)(l:List I)(hn:l.Nodup)
 (hD:∀i j,i≠j→∀x,D i x→¬D j x):DisjointList D l:=by
 induction l with
 |nil=>trivial
 |cons i l ih=>
   have hn':=List.nodup_cons.mp hn
   refine ⟨?_,ih hn'.2⟩
   intro x hi hx
   obtain ⟨j,hj,hjD⟩:=(unionList_mem D l x).mp hx
   exact hD i j (fun e=>hn'.1 (by rwa[e])) x hi hjD
theorem half_copy_in_convex {d:Nat}(S T:V (K:=K) d→Prop)(hT:Convex T)(hST:∀x,S x→T x)
 (h0:S zeroV)(y:V (K:=K) d)(hy:T y)(t:K)(ht:0≤t)(ht1:t≤(2:K)⁻¹):
 ∀x,TransSet (scale t y) (DilSet (2:K)⁻¹ S) x→T x:=by
 intro x hx
 obtain ⟨w,⟨z,hz,rfl⟩,rfl⟩:=hx
 have h1:=hT y zeroV (2*t) (by grind) (by grind) hy (hST _ h0)
 have h2:=hT _ z (2:K)⁻¹ (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by grind) h1 (hST _ hz)
 have e:mix (2:K)⁻¹ (mix (2*t) y zeroV) z=add (scale t y) (scale (2:K)⁻¹ z):=by
   funext i;unfold mix zeroV add scale;grind
 rwa[e] at h2
theorem half_copies_packing {d N:Nat}(M:AffineVolumeModel d K)(S T:V (K:=K) d→Prop)(F:Frame (K:=K) d)
 (C w:K)(hC:0<C)(hw:0<w)(i:Fin d)(y:V (K:=K) d)(hwEq:mag (F.coord y i)=w)
 (hB:∀z,S z→Bound C (F.coord z i))(h0:S zeroV)
 (hS:M.valid S)(hTv:M.valid T)(hT:Convex T)(hST:∀x,S x→T x)(hy:T y)
 (hN:4*C*(N:K)≤w):
 (N:K)*power (2:K)⁻¹ d*M.vol S≤M.vol T:=by
 let t:=fun j:Fin N=>(j.val:K)*(2*C)*w⁻¹
 let D:=fun j=>TransSet (scale (t j) y) (DilSet (2:K)⁻¹ S)
 have hwne:w≠0:=by grind
 have hW:0<w⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hw
 have hC2:0<2*C:=by grind
 have htn:∀j,0≤t j:=by
   intro j
   unfold t
   exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (R141AdmissibleCoupling.nat_nonneg _) (by grind)) (by grind)
 have ht1:∀j,t j≤(2:K)⁻¹:=by
   intro j
   have hc:((j.val:Nat):K)≤(N:K):=SmartRealCompactness.nat_le (by omega)
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hc (show 0≤4*C by grind)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right hN (show 0≤w⁻¹ by grind)
   have h3:=OrderedRing.mul_le_mul_of_nonneg_right h1 (show 0≤w⁻¹ by grind)
   have he:w*w⁻¹=1:=Field.mul_inv_cancel hwne
   rw[he] at h2
   unfold t
   grind
 have hSub:∀j x,D j x→T x:=fun j=>half_copy_in_convex S T hT hST h0 y hy (t j) (htn j) (ht1 j)
 have hDil:=M.dilate_valid (2:K)⁻¹ S (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) hS
 have hD:∀j,M.valid (D j):=fun j=>M.trans_valid _ _ hDil
 have hVol:∀j,M.vol (D j)=power (2:K)⁻¹ d*M.vol S:=by
   intro j;unfold D;rw[M.trans _ _ hDil,M.dilate _ _ (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) hS]
 have hdis:∀j k,j≠k→∀x,D j x→¬D k x:=by
   intro j k hne x hj hk
   obtain ⟨a,⟨u,hu,rfl⟩,he1⟩:=hj
   obtain ⟨b,⟨v,hv,rfl⟩,he2⟩:=hk
   have he:add (scale (t j) y) (scale (2:K)⁻¹ u)=add (scale (t k) y) (scale (2:K)⁻¹ v):=he1.symm.trans he2
   have hEq:=congrArg (fun q=>F.coord q i) he
   change F.coord (add (scale (t j) y) (scale (2:K)⁻¹ u)) i=F.coord (add (scale (t k) y) (scale (2:K)⁻¹ v)) i at hEq
   rw[F.coord_lin.1,F.coord_lin.1,F.coord_lin.2,F.coord_lin.2,F.coord_lin.2,F.coord_lin.2] at hEq
   unfold add scale at hEq
   have hbU:=hB u hu
   have hbV:=hB v hv
   have hDiff:=bound_sub _ _ _ _ hbV hbU
   have hh:Bound (2:K)⁻¹ (2:K)⁻¹:=by unfold Bound;grind
   have hProd:Bound ((2:K)⁻¹*(C+C)) ((2:K)⁻¹*(F.coord v i-F.coord u i)):=bounded_mul _ _ _ _ hh hDiff
   have heC:(2:K)⁻¹*(C+C)=C:=by grind
   rw[heC] at hProd
   have hEq':(t j-t k)*F.coord y i=(2:K)⁻¹*(F.coord v i-F.coord u i):=by grind
   rw[←hEq'] at hProd
   have hJ:((j.val:Nat):K)+1≤(k.val:K)∨((k.val:Nat):K)+1≤(j.val:K):=by
     by_cases h:j.val<k.val
     · left
       have hh:=SmartRealCompactness.nat_le (K:=K) (show j.val+1≤k.val by omega)
       grind
     · right
       have hneq:j.val≠k.val:=fun he=>hne (Fin.ext he)
       have hh:=SmartRealCompactness.nat_le (K:=K) (show k.val+1≤j.val by omega)
       grind
   have hStep:Bound C (((j.val:K)-(k.val:K))*(2*C)*w⁻¹*F.coord y i):=by
     have e:(t j-t k)*F.coord y i=((j.val:K)-(k.val:K))*(2*C)*w⁻¹*F.coord y i:=by unfold t;grind
     rwa[e] at hProd
   have hhSign:w=F.coord y i∨w= -F.coord y i:=by
     unfold mag at hwEq
     split at hwEq
     · exact Or.inl hwEq.symm
     · exact Or.inr hwEq.symm
   rcases hhSign with hPos|hNeg
   · have hScale:w⁻¹*F.coord y i=1:=by rw[←hPos];grind
     have heq:((j.val:K)-(k.val:K))*(2*C)*w⁻¹*F.coord y i=((j.val:K)-(k.val:K))*(2*C):=by grind
     rw[heq] at hStep
     rcases hJ with hJ|hJ
     · have hM:=OrderedRing.mul_le_mul_of_nonneg_right hJ (show 0≤2*C by grind)
       unfold Bound at hStep;grind
     · have hM:=OrderedRing.mul_le_mul_of_nonneg_right hJ (show 0≤2*C by grind)
       unfold Bound at hStep;grind
   · have hScale:w⁻¹*F.coord y i= -1:=by
       have e:F.coord y i= -w:=by grind
       rw[e];grind
     have heq:((j.val:K)-(k.val:K))*(2*C)*w⁻¹*F.coord y i= -(((j.val:K)-(k.val:K))*(2*C)):=by grind
     rw[heq] at hStep
     rcases hJ with hJ|hJ
     · have hM:=OrderedRing.mul_le_mul_of_nonneg_right hJ (show 0≤2*C by grind)
       unfold Bound at hStep;grind
     · have hM:=OrderedRing.mul_le_mul_of_nonneg_right hJ (show 0≤2*C by grind)
       unfold Bound at hStep;grind
 let l:=List.finRange N
 have hDList:DisjointList D l:=disjoint_of_nodup D l (List.nodup_finRange N) hdis
 obtain ⟨hU,hLB⟩:=unionList_volume_lower M T hTv D hD (power (2:K)⁻¹ d*M.vol S)
    (fun j=>by rw[hVol];exact Std.le_refl _) l hDList
 have hUsub:∀x,unionList D l x→T x:=by
   intro x hx;obtain ⟨j,_,hj⟩:=(unionList_mem D l x).mp hx
   exact hSub j x hj
 have hM:=M.mono _ _ hU hTv hUsub
 have he:l.length=N:=List.length_finRange
 rw[he] at hLB
 grind
end R141AffineFrame
#print axioms R141AffineFrame.half_copies_packing

namespace R141AffineFrame
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartRealCompactness SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem cone_comparison (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel d K)(S T:V (K:=K) d→Prop)
 (hS:M.valid S)(hTv:M.valid T)(hSVol:0<M.vol S)
 (hSC:Convex S)(hSym:Symmetric S)(δ:K)(hδ:0<δ)(hBox:ContainsBox δ S)(hMax:MaxLinear S)
 (hTC:Convex T)(hST:∀x,S x→T x)(y:V (K:=K) d)(hy:T y)(R:K)(hR:M.vol T≤R*M.vol S):
 let k:=power (2:K)⁻¹ d
 let C:=coeffBound (K:=K) d
 DilSet (4*C*(k⁻¹+1)*k⁻¹*R) S y:=by
 let k:=power (2:K)⁻¹ d
 let C:=coeffBound (K:=K) d
 have hk:0<k:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d
 have hC:0<C:=coeff_positive d
 have hi:0<k⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hk
 have hS0:M.vol S≤M.vol T:=M.mono _ _ hS hTv hST
 have hR1:1≤R:=by
   by_cases h:1≤R
   · exact h
   · have hM:=OrderedRing.mul_lt_mul_of_pos_right (show R<1 by grind) hSVol
     grind
 have hA:0≤R*k⁻¹:=OrderedRing.mul_nonneg (by grind) (by grind)
 obtain ⟨n,hn,hn1⟩:=nat_ceiling_strict sup (R*k⁻¹) hA
 have h0:S zeroV:=hBox _ (fun i=>by unfold zeroV Bound;grind)
 obtain ⟨F,hP,hB⟩:=frame_exists d S δ hδ hSym hBox hMax
 have hBound:∀i,mag (F.coord y i)≤4*C*(R*k⁻¹+1):=by
   intro i
   let w:=mag (F.coord y i)
   by_cases h:w≤4*C*(R*k⁻¹+1)
   · exact h
   · have hL:0<4*C*(R*k⁻¹+1):=OrderedRing.mul_pos (by grind) (by grind)
     have hw:0<w:=by grind
     have hN:=OrderedRing.mul_le_mul_of_nonneg_left hn1 (show 0≤4*C by grind)
     have hPack:=half_copies_packing (N:=n) M S T F C w hC hw i y rfl (fun z hz=>hB z hz i) h0 hS hTv hTC hST hy (by grind)
     change (n:K)*k*M.vol S≤M.vol T at hPack
     have hnk:=OrderedRing.mul_lt_mul_of_pos_right hn hk
     have hkne:k≠0:=by grind
     have hEq:R*k⁻¹*k=R:=by grind
     rw[hEq] at hnk
     have hCon:=OrderedRing.mul_lt_mul_of_pos_right hnk hSVol
     grind
 let L:=4*C*(k⁻¹+1)*k⁻¹*R
 have hL:0<L:=by
   unfold L
   exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) hi) (by grind)
 have hLne:L≠0:=by grind
 have hLi:0<L⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hL
 have hkne:k≠0:=by grind
 have hR2:4*C*(R*k⁻¹+1)≤L*k:=by
   have he:L*k=4*C*(k⁻¹+1)*R:=by unfold L;grind
   rw[he]
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hR1 (show 0≤4*C by grind)
   grind
 let z:=scale L⁻¹ y
 have hzB:Cube k (F.coord z):=by
   intro i
   have hM:=hBound i
   have hB':Bound (L*k) (F.coord y i):=bound_relax _ _ _ (mag_bound _) (Std.le_trans hM hR2)
   have hI:Bound L⁻¹ L⁻¹:=by unfold Bound;grind
   have hT:Bound (L⁻¹*(L*k)) (L⁻¹*F.coord y i):=bounded_mul _ _ _ _ hI hB'
   have he:L⁻¹*(L*k)=k:=by grind
   rw[he] at hT
   unfold z
   rw[F.coord_lin.2]
   exact hT
 have hz:S z:=frame_cube_inner S F hSC hSym h0 hP z ⟨F.coord z,hzB,F.inverse_right z⟩
 refine ⟨z,hz,?_⟩
 funext i
 unfold z scale
 grind
end R141AffineFrame
#print axioms R141AffineFrame.cone_comparison

