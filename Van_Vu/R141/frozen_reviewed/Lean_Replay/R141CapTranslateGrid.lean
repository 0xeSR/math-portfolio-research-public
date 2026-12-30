import R141CapPartVolume
namespace R141GreedyCapPacking
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem translate_grid_97 {d:Nat}(sup:SupExists (K:=K))(M:AffineVolumeModel d K)(S:V (K:=K) d→Prop)(c:V (K:=K) d)
 (hS:M.valid S)(hSym:Symmetric S)(hCvx:Convex S)(hVol:0<M.vol S):
 ∃l:List {x:V (K:=K) d // TransSet c (DilSet 4 S) x},
 (l.length:K)≤power (97:K) d∧
 ∀x,TransSet c (DilSet 4 S) x→∃z,z∈l∧∃v,S v∧z.val=add x (scale (12:K)⁻¹ v):=by
 let δ:K:=(24:K)⁻¹
 have hd:0<δ:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hd24:24*δ=1:=Field.mul_inv_cancel (by grind)
 let X:Type:={x:V (K:=K) d // TransSet c (DilSet 4 S) x}
 let D:=fun x:X=>TransSet x.val (DilSet δ S)
 let A:=TransSet c (DilSet (4+δ) S)
 let l0:=power δ d*M.vol S
 have hδ:0<power δ d:=power_positive δ hd d
 have hl0:0<l0:=OrderedRing.mul_pos hδ hVol
 have hD0:=M.dilate_valid δ S (Std.le_of_lt hd) hS
 have hD:∀x:X,M.valid (D x):=fun x=>M.trans_valid x.val _ hD0
 have hA0:=M.dilate_valid (4+δ) S (by grind) hS
 have hA:M.valid A:=M.trans_valid c _ hA0
 have hDVol:∀x:X,l0≤M.vol (D x):=by
   intro x;unfold D
   rw[M.trans x.val _ hD0,M.dilate δ S (Std.le_of_lt hd) hS]
   exact Std.le_refl _
 have hSub:∀x:X,∀z,D x z→A z:=by
   intro x z hz
   obtain ⟨b,⟨v,hv,rfl⟩,hz⟩:=hz
   obtain ⟨y,⟨u,hu,rfl⟩,hx⟩:=x.property
   let θ:K:=4/(4+δ)
   have hInv:0<(4+δ)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   have hc:=Field.mul_inv_cancel (show 4+δ≠0 by grind)
   have hθ:0≤θ:=by unfold θ;have hh:=OrderedRing.mul_pos (show 0<(4:K) by grind) hInv;grind
   have hθ1:θ≤1:=by
     have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show (4:K)≤4+δ by grind) (Std.le_of_lt hInv)
     unfold θ;grind
   let w:=mix θ u v
   have hw:S w:=hCvx u v θ hθ hθ1 hu hv
   refine ⟨scale (4+δ) w,⟨w,hw,rfl⟩,?_⟩
   rw[hz,hx]
   funext i;unfold add scale w mix θ;grind
 obtain ⟨l,hDis,hL,hCover⟩:=finite_greedy_packing sup M A hA D hD hSub l0 hl0 hDVol
 have hVolA:M.vol A=power (4+δ) d*M.vol S:=by unfold A;rw[M.trans c _ hA0,M.dilate (4+δ) S (by grind) hS]
 rw[hVolA] at hL
 have hRatio:4+δ=97*δ:=by grind
 have hPow:power (4+δ) d=power (97:K) d*power δ d:=by rw[hRatio,power_product]
 rw[hPow] at hL
 have hL':(l.length:K)*l0≤power (97:K) d*l0:=by unfold l0 at *;grind
 have hSize:(l.length:K)≤power (97:K) d:=(Field.IsOrdered.mul_le_mul_iff_of_pos_right hl0).1 hL'
 refine ⟨l,hSize,?_⟩
 intro x hx
 obtain ⟨z,hz,w,hwX,hwZ⟩:=hCover ⟨x,hx⟩
 obtain ⟨e,⟨u,hu,rfl⟩,he⟩:=hwX
 obtain ⟨f,⟨v,hv,rfl⟩,hf⟩:=hwZ
 let q:=mix (2:K)⁻¹ u (neg v)
 have hHalf:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have h12:(12:K)*(12:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h2:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hH1:(2:K)⁻¹≤1:=by grind
 have hq:S q:=hCvx u (neg v) (2:K)⁻¹ hHalf hH1 hu (hSym v hv)
 have hEq:(12:K)⁻¹=2*δ:=by grind
 refine ⟨z,hz,q,hq,?_⟩
 have hh:add x (scale δ u)=add z.val (scale δ v):=he.symm.trans hf
 funext i
 have hhI:=congrFun hh i
 unfold add scale at hhI ⊢
 rw[hEq]
 unfold q mix neg
 grind
end R141GreedyCapPacking
#print axioms R141GreedyCapPacking.translate_grid_97

