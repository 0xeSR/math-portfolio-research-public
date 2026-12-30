
import R141AffineFrame
namespace R141AffineFrame
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Admissible R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def Cube {d:Nat}(c:K)(x:V (K:=K) d):Prop:=∀i,Bound c (x i)
theorem signed_scale_in {d:Nat}(S:V (K:=K) d→Prop)(hC:Convex S)(hS:Symmetric S)(h0:S zeroV)
 (x:V (K:=K) d)(hx:S x)(c:K)(hc:Bound 1 c):S (scale c x):=by
 by_cases h:0≤c
 · exact scale_in S hC h0 x hx c h hc.2
 · have hn:S (neg x):=hS x hx
   have hh:=scale_in S hC h0 (neg x) hn (-c) (by grind) (by unfold Bound at hc;grind)
   have e:scale (-c) (neg x)=scale c x:=by funext i;unfold scale neg;grind
   rwa[e] at hh
theorem small_coefficient_sum_in {d m:Nat}(S:V (K:=K) d→Prop)(hC:Convex S)(hS:Symmetric S)(h0:S zeroV)
 (v:Fin m→V (K:=K) d)(hv:∀i,S (v i))(c:V (K:=K) m)(hc:∀i,Bound (power (2:K)⁻¹ m) (c i)):
 S (liftSum v c):=by
 induction m with
 |zero=>
   have e:liftSum v c=zeroV:=by funext j;rfl
   rwa[e]
 |succ m ih=>
   let v0:=fun i:Fin m=>v i.castSucc
   let c0:=fun i:Fin m=>2*c i.castSucc
   have hP:0<power (2:K)⁻¹ m:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) m
   have h2:Bound 2 (2:K):=by unfold Bound;grind
   have hq:∀i:Fin (m+1),Bound (power (2:K)⁻¹ m) (2*c i):=by
     intro i
     have hh:=bounded_mul _ _ _ _ h2 (hc i)
     have e:2*power (2:K)⁻¹ (m+1)=power (2:K)⁻¹ m:=by simp only[power];grind
     change Bound (2*power (2:K)⁻¹ (m+1)) _ at hh
     rwa[e] at hh
   have hA:S (liftSum v0 c0):=ih v0 (fun i=>hv i.castSucc) c0 (fun i=>hq i.castSucc)
   have hP1:∀n,power (2:K)⁻¹ n≤1:=by
     intro n;induction n with
     |zero=>unfold power;grind
     |succ n ih=>
       have h:=OrderedRing.mul_le_mul_of_nonneg_left ih (Field.IsOrdered.inv_nonneg_iff.mpr (by grind : 0≤(2:K)))
       unfold power;grind
   have hB:S (scale (2*c (Fin.last m)) (v (Fin.last m))):=
     signed_scale_in S hC hS h0 _ (hv _) _ (bound_relax _ _ _ (hq _) (hP1 m))
   have hM:=hC _ _ (2:K)⁻¹ (Field.IsOrdered.inv_nonneg_iff.mpr (by grind)) (by grind) hA hB
   have e:mix (2:K)⁻¹ (liftSum v0 c0) (scale (2*c (Fin.last m)) (v (Fin.last m)))=liftSum v c:=by
     funext j
     unfold mix liftSum VecSum scale v0 c0
     have ee:(fun i:Fin m=>2*c i.castSucc*v i.castSucc j)=(fun i=>2*(c i.castSucc*v i.castSucc j)):=by funext i;grind
     rw[ee,sumV_scale]
     simp only[sumV]
     grind
   rwa[e] at hM

theorem frame_cube_inner {d:Nat}(S:V (K:=K) d→Prop)(F:Frame (K:=K) d)
 (hC:Convex S)(hS:Symmetric S)(h0:S zeroV)(hP:∀i,S (F.synth (unitV i))):
 ∀x,Image F.synth (Cube (power (2:K)⁻¹ d)) x→S x:=by
 intro x hx
 obtain ⟨c,hc,rfl⟩:=hx
 rw[linear_column_expansion _ F.synth_lin c]
 exact small_coefficient_sum_in S hC hS h0 _ hP c hc
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem frame_cube_outer {d:Nat}(S:V (K:=K) d→Prop)(F:Frame (K:=K) d)
 (hB:∀x,S x→∀i,Bound (coeffBound d) (F.coord x i)):
 ∀x,S x→Image F.synth (Cube (coeffBound d)) x:=by
 intro x hx
 exact ⟨F.coord x,hB x hx,F.inverse_right x⟩

def dualSynth {d:Nat}(F:Frame (K:=K) d)(z:V (K:=K) d):V (K:=K) d:=fun i=>dot z (F.coord (unitV i))
def dualCoord {d:Nat}(F:Frame (K:=K) d)(p:V (K:=K) d):V (K:=K) d:=fun i=>dot p (F.synth (unitV i))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_unit {d:Nat}(x:V (K:=K) d)(i:Fin d):dot x (unitV i)=x i:=by
 rw[dot_comm];exact unit_sum i x
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_synth_evaluation {d:Nat}(F:Frame (K:=K) d)(z x:V (K:=K) d):dot (dualSynth F z) x=dot z (F.coord x):=by
 let f:=fun x=>dot z (F.coord x)
 have hf:LinearScalar f:=by
   constructor
   · intro x y;unfold f;rw[F.coord_lin.1,dot_add]
   · intro a x;unfold f;rw[F.coord_lin.2,dot_scale]
 exact (linear_scalar_dot f hf x).symm
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_coord_evaluation {d:Nat}(F:Frame (K:=K) d)(p z:V (K:=K) d):dot (dualCoord F p) z=dot p (F.synth z):=by
 let f:=fun z=>dot p (F.synth z)
 have hf:LinearScalar f:=by
   constructor
   · intro x y;unfold f;rw[F.synth_lin.1,dot_add]
   · intro a x;unfold f;rw[F.synth_lin.2,dot_scale]
 exact (linear_scalar_dot f hf z).symm
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_synth_linear {d:Nat}(F:Frame (K:=K) d):Linear (dualSynth F):=by
 constructor
 · intro x y;funext i
   unfold dualSynth
   change dot (add x y) (F.coord (unitV i))=dot x (F.coord (unitV i))+dot y (F.coord (unitV i))
   rw[dot_comm,dot_add,dot_comm (F.coord (unitV i)) x,dot_comm (F.coord (unitV i)) y]
 · intro a x;funext i;unfold dualSynth scale
   have h:dot (R141Polar.scale a x) (F.coord (unitV i))=a*dot x (F.coord (unitV i)):=by rw[dot_comm,dot_scale,dot_comm (F.coord (unitV i)) x]
   exact h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_coord_linear {d:Nat}(F:Frame (K:=K) d):Linear (dualCoord F):=by
 constructor
 · intro x y;funext i
   unfold dualCoord
   change dot (add x y) (F.synth (unitV i))=dot x (F.synth (unitV i))+dot y (F.synth (unitV i))
   rw[dot_comm,dot_add,dot_comm (F.synth (unitV i)) x,dot_comm (F.synth (unitV i)) y]
 · intro a x;funext i
   unfold dualCoord
   change dot (scale a x) (F.synth (unitV i))=a*dot x (F.synth (unitV i))
   rw[dot_comm,dot_scale,dot_comm (F.synth (unitV i)) x]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_inverse_left {d:Nat}(F:Frame (K:=K) d)(z:V (K:=K) d):dualCoord F (dualSynth F z)=z:=by
 funext i;unfold dualCoord
 rw[dual_synth_evaluation,F.inverse_left,dot_unit]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dual_inverse_right {d:Nat}(F:Frame (K:=K) d)(p:V (K:=K) d):dualSynth F (dualCoord F p)=p:=by
 funext i;unfold dualSynth
 rw[dual_coord_evaluation,F.inverse_right,dot_unit]
def dualFrame {d:Nat}(F:Frame (K:=K) d):Frame (K:=K) d:={
 synth:=dualSynth F,coord:=dualCoord F,synth_lin:=dual_synth_linear F,coord_lin:=dual_coord_linear F,
 inverse_left:=dual_inverse_left F,inverse_right:=dual_inverse_right F}
theorem coeff_positive (d:Nat):0<(coeffBound d:K):=by
 cases d with
 |zero=>unfold coeffBound;grind
 |succ d=>
   have h:=OrderedRing.mul_nonneg (R141AdmissibleCoupling.nat_nonneg (K:=K) d) (coeff_nonnegative d)
   unfold coeffBound;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem polar_cube_outer {d:Nat}(S:V (K:=K) d→Prop)(F:Frame (K:=K) d)
 (hP:∀i,S (F.synth (unitV i))):∀p,PolarRadius S 1 p→Image (dualFrame F).synth (Cube 1) p:=by
 intro p hp
 refine ⟨dualCoord F p,?_,dual_inverse_right F p⟩
 intro i
 exact hp _ (hP i)
theorem polar_cube_inner {d:Nat}(S:V (K:=K) d→Prop)(F:Frame (K:=K) d)
 (hB:∀x,S x→∀i,Bound (coeffBound d) (F.coord x i)):
 ∀p,Image (dualFrame F).synth (Cube (((d+1:Nat):K)*coeffBound d)⁻¹) p→PolarRadius S 1 p:=by
 intro p hp x hx
 obtain ⟨z,hz,rfl⟩:=hp
 change Bound 1 (dot (dualSynth F z) x)
 rw[dual_synth_evaluation]
 let C:K:=coeffBound d
 let D:K:=(((d+1:Nat):K)*C)⁻¹
 have hC:0<C:=coeff_positive d
 have hDC:0<((d+1:Nat):K)*C:=OrderedRing.mul_pos (by grind) hC
 have hDi:0<D:=Field.IsOrdered.inv_pos_iff.mpr hDC
 have h:=bounded_sum (fun i=>z i*F.coord x i) (D*C) (fun i=>bounded_mul _ _ _ _ (hz i) (hB x hx i))
 have hA:0≤D*C:=OrderedRing.mul_nonneg (by grind) (by grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right (show (d:K)≤((d+1:Nat):K) by grind) hA
 have hNe:((d+1:Nat):K)*C≠0:=by grind
 have e:((d+1:Nat):K)*(D*C)=1:=by unfold D;grind
 rw[e] at hM
 exact bound_relax _ _ _ h hM
end R141AffineFrame
#print axioms R141AffineFrame.frame_cube_inner
#print axioms R141AffineFrame.dual_inverse_left
#print axioms R141AffineFrame.polar_cube_inner
#print axioms R141AffineFrame.polar_cube_outer

namespace R141AffineFrame
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141WetUpper SmartRealCompactness SmartSupConvolution R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
-- Standard linear change of variables and coordinate-box volume, kept as
-- named measure semantics instead of assuming any polar inequality.
structure LinearVolume {d:Nat}(M:AffineVolumeModel d K) where
 factor:Frame (K:=K) d→K
 positive:∀F,0<factor F
 image_valid:∀(F:Frame (K:=K) d) A,M.valid A→M.valid (Image F.synth A)
 image_volume:∀(F:Frame (K:=K) d) A,M.valid A→M.vol (Image F.synth A)=factor F*M.vol A
 dual_reciprocal:∀F,factor F*factor (dualFrame F)=1
 cube_valid:∀c,0≤c→M.valid (Cube c)
 cube_volume:∀c,0≤c→M.vol (Cube c)=power (2*c) d

theorem polar_product_bounds {d:Nat}(M:AffineVolumeModel d K)(L:LinearVolume M)
 (S:V (K:=K) d→Prop)(hValid:M.valid S)(hPolar:M.valid (PolarRadius S 1))
 (hC:Convex S)(hS:Symmetric S)(δ:K)(hδ:0<δ)(hBox:ContainsBox δ S)(hMax:MaxLinear S):
 let c:=coeffBound (K:=K) d
 let k:=power (2:K)⁻¹ d
 let D:=(((d+1:Nat):K)*c)⁻¹
 power (2*k) d*power (2*D) d≤M.vol S*M.vol (PolarRadius S 1)∧
 M.vol S*M.vol (PolarRadius S 1)≤power (2*c) d*power (2:K) d:=by
 let c:=coeffBound (K:=K) d
 let k:=power (2:K)⁻¹ d
 let D:=(((d+1:Nat):K)*c)⁻¹
 have hc:0<c:=coeff_positive d
 have hk:0<k:=power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) d
 have hD:0<D:=Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos (by grind) hc)
 have h0:S zeroV:=hBox _ (fun i=>by unfold zeroV Bound;grind)
 obtain ⟨F,hP,hB⟩:=frame_exists d S δ hδ hS hBox hMax
 let f:=L.factor F
 let q:=L.factor (dualFrame F)
 have hf:0<f:=L.positive F
 have hq:0<q:=L.positive _
 have hFQ:f*q=1:=L.dual_reciprocal F
 have hpr1:=M.mono _ _ (L.image_valid F _ (L.cube_valid k (by grind))) hValid (frame_cube_inner S F hC hS h0 hP)
 rw[L.image_volume F _ (L.cube_valid k (by grind)),L.cube_volume k (by grind)] at hpr1
 have hpr2:=M.mono _ _ hValid (L.image_valid F _ (L.cube_valid c (by grind))) (frame_cube_outer S F hB)
 rw[L.image_volume F _ (L.cube_valid c (by grind)),L.cube_volume c (by grind)] at hpr2
 have hpo1:=M.mono _ _ (L.image_valid (dualFrame F) _ (L.cube_valid D (by grind))) hPolar (polar_cube_inner S F hB)
 rw[L.image_volume _ _ (L.cube_valid D (by grind)),L.cube_volume D (by grind)] at hpo1
 have hpo2:=M.mono _ _ hPolar (L.image_valid (dualFrame F) _ (L.cube_valid 1 (by grind))) (polar_cube_outer S F hP)
 rw[L.image_volume _ _ (L.cube_valid 1 (by grind)),L.cube_volume 1 (by grind)] at hpo2
 have hEq:2*(1:K)=2:=by grind
 rw[hEq] at hpo2
 change f*power (2*k) d≤M.vol S at hpr1
 change M.vol S≤f*power (2*c) d at hpr2
 change q*power (2*D) d≤M.vol (PolarRadius S 1) at hpo1
 change M.vol (PolarRadius S 1)≤q*power (2:K) d at hpo2
 have h1:0≤f*power (2*k) d:=OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (power_positive _ (by grind) d))
 have h2:0≤q*power (2:K) d:=OrderedRing.mul_nonneg (by grind) (Std.le_of_lt (power_positive _ (by grind) d))
 have hV1:=M.nonneg S hValid
 have hV2:=M.nonneg (PolarRadius S 1) hPolar
 have hL1:=OrderedRing.mul_le_mul_of_nonneg_left hpo1 h1
 have hL2:=OrderedRing.mul_le_mul_of_nonneg_right hpr1 hV2
 have hU1:=OrderedRing.mul_le_mul_of_nonneg_left hpo2 hV1
 have hU2:=OrderedRing.mul_le_mul_of_nonneg_right hpr2 h2
 have hEL:(f*power (2*k) d)*(q*power (2*D) d)=power (2*k) d*power (2*D) d:=by grind
 have hEU:(f*power (2*c) d)*(q*power (2:K) d)=power (2*c) d*power (2:K) d:=by grind
 rw[hEL] at hL1
 rw[hEU] at hU2
 exact ⟨Std.le_trans hL1 hL2,Std.le_trans hU1 hU2⟩
end R141AffineFrame
#print axioms R141AffineFrame.polar_product_bounds

