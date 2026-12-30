
import R141CentroidSymmetricCore
namespace R141WetUpper
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141CentroidOutline R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem wet_upper_power (sup:SupExists (K:=K)){d:Nat}(M:AffineVolumeModel (d+1) K)(A B:V (K:=K) (d+1)→Prop)
 (hA:Convex A)(h0:A zeroV)(hB:Symmetric B)(hBA:∀x,B x→A x)
 (hAv:M.valid A)(hBv:M.valid B)(hApos:0<M.vol A)(C:K)(hC:0<C)(hCompare:M.vol A≤C*M.vol B)
 (t:K)(ht:0<t)(hWetv:M.valid (Wet M A t)):
 power (M.vol (Wet M A t)) (d+1)≤4*(1+power (((d+1:Nat):K)) (d+1))*C*t*power (M.vol A) d:=by
 let a:=M.vol A
 let b:=M.vol B
 let W:=M.vol (Wet M A t)
 let D:K:=((d+1:Nat):K)
 let Q:=power D (d+1)
 have ha:0<a:=hApos
 have hb:0<b:=by
   by_cases h:0<b
   · exact h
   · have hh:=OrderedRing.mul_le_mul_of_nonneg_left (show b≤0 by grind) (show 0≤C by grind)
     change a≤C*b at hCompare
     grind
 have hW:0≤W:=M.nonneg _ hWetv
 have hD:0<D:=cast_succ_positive d
 have hQ:0<Q:=power_positive D hD (d+1)
 have hpa:0≤power a d:=Std.le_of_lt (power_positive a ha d)
 by_cases hsmall:4*t≤b
 · obtain ⟨u,hu,hu1,hU,hWet⟩:=wet_upper_root sup (show 0<d+1 by omega) M A B hA h0 hB hBA hAv hBv t ht hsmall hWetv
   change power u (d+1)*b=4*t at hU
   change W≤D*u*a at hWet
   have hP:=power_monotone W (D*u*a) hW hWet (d+1)
   rw[power_product,power_product] at hP
   change power W (d+1)≤Q*power u (d+1)*power a (d+1) at hP
   have hU0:0≤power u (d+1):=Std.le_of_lt (power_positive u hu (d+1))
   have hC1:=OrderedRing.mul_le_mul_of_nonneg_left hCompare hU0
   change power u (d+1)*a≤power u (d+1)*(C*b) at hC1
   have he:power u (d+1)*(C*b)=4*C*t:=by grind
   rw[he] at hC1
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hC1 (OrderedRing.mul_nonneg (show 0≤Q by grind) hpa)
   have he2:Q*power u (d+1)*power a (d+1)=(power u (d+1)*a)*(Q*power a d):=by simp only[power];grind
   rw[he2] at hP
   have hFin:=Std.le_trans hP hM
   have hBound:=OrderedRing.mul_le_mul_of_nonneg_right (show Q≤1+Q by grind)
     (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤4*C by grind) (show 0≤t by grind)) hpa)
   change power W (d+1)≤4*(1+Q)*C*t*power a d
   grind
 · have hSub:∀x,Wet M A t x→A x:=by intro x hx;obtain ⟨u,y,hx,_⟩:=hx;exact hx.1
   have hWet:=M.mono _ _ hWetv hAv hSub
   change W≤a at hWet
   have hP:=power_monotone W a hW hWet (d+1)
   have hC2:=OrderedRing.mul_le_mul_of_nonneg_left (show b≤4*t by grind) (show 0≤C by grind)
   change a≤C*b at hCompare
   have hA2:a≤4*C*t:=by grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_right hA2 hpa
   change a*power a d≤4*C*t*power a d at hM
   have hBound:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:K)≤1+Q by grind)
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤4*C by grind) (show 0≤t by grind)) hpa)
   change power W (d+1)≤4*(1+Q)*C*t*power a d
   rw[show power a (d+1)=a*power a d by rfl] at hP
   grind
end R141WetUpper
#print axioms R141WetUpper.wet_upper_power

namespace R141WetUpper
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141HullContinuity R141CentroidOutline R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem trans_convex {d:Nat}(A:V (K:=K) d→Prop)(hA:Convex A)(v:V (K:=K) d):
 Convex (TransSet v A):=by
 intro x y t ht ht1 hx hy
 obtain ⟨a,ha,rfl⟩:=hx
 obtain ⟨b,hb,rfl⟩:=hy
 refine ⟨mix t a b,hA a b t ht ht1 ha hb,?_⟩
 funext i;unfold mix add;grind
theorem cap_translate {d:Nat}(A:V (K:=K) d→Prop)(v u:V (K:=K) d)(a:K):
 Capped (TransSet v A) u (a+dot u v)=TransSet v (Capped A u a):=by
 funext x;apply propext;constructor
 · intro hx
   obtain ⟨hA,hC⟩:=hx
   obtain ⟨z,hz,rfl⟩:=hA
   refine ⟨z,⟨hz,?_⟩,rfl⟩
   rw[dot_add] at hC;grind
 · rintro ⟨z,hz,rfl⟩
   refine ⟨⟨z,hz.1,rfl⟩,?_⟩
   rw[dot_add]
   have h:=hz.2;grind
theorem wet_translate {d:Nat}(M:AffineVolumeModel d K)(A:V (K:=K) d→Prop)(hA:M.valid A)(v:V (K:=K) d)(t:K):
 Wet M (TransSet v A) t=TransSet v (Wet M A t):=by
 funext x;apply propext;constructor
 · rintro ⟨u,a,hC,hV⟩
   let b:=a-dot u v
   have e:b+dot u v=a:=by unfold b;grind
   have he:=cap_translate A v u b
   rw[e] at he
   rw[he] at hC hV
   rw[M.trans _ _ (M.cap_valid _ hA _ _)] at hV
   obtain ⟨z,hz,rfl⟩:=hC
   exact ⟨z,⟨u,b,hz,hV⟩,rfl⟩
 · rintro ⟨z,⟨u,a,hC,hV⟩,rfl⟩
   refine ⟨u,a+dot u v,?_,?_⟩
   · rw[cap_translate];exact ⟨z,hC,rfl⟩
   · rw[cap_translate,M.trans _ _ (M.cap_valid _ hA _ _)];exact hV
theorem centroid_uniform_wet_upper (sup:SupExists (K:=K)){A:Type}{d:Nat}(M:AffineVolumeModel (d+1) K)
 (normal:A→V (K:=K) (d+1))(off:A→K)(hA:M.valid (Body normal off))
 (D:VolumeCentroid M (Body normal off))(hPos:0<M.vol (Body normal off))
 (t:K)(ht:0<t)(hWet:M.valid (Wet M (Body normal off) t)):
 let r:=2*(power (2:K)⁻¹ (d+1))⁻¹
 power (M.vol (Wet M (Body normal off) t)) (d+1)≤
 4*(1+power (((d+1:Nat):K)) (d+1))*power r (d+1)*t*power (M.vol (Body normal off)) d:=by
 let C:=Body normal off
 let g:=centroid D
 let r:=2*(power (2:K)⁻¹ (d+1))⁻¹
 let S:=Shape normal off g
 let A0:=TransSet (neg g) C
 have hr:0<r:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (power_positive _ (Field.IsOrdered.inv_pos_iff.mpr (by grind)) _))
 obtain ⟨hg,hSv,hSym,hSC,hLo,hHi,_⟩:=centroid_symmetric_core M normal off hA D hPos
 have hA0:M.valid A0:=M.trans_valid _ _ hA
 have hA0V:M.vol A0=M.vol C:=M.trans _ _ hA
 have hA0C:Convex A0:=trans_convex C (body_convex normal off) _
 have hZ:A0 zeroV:=by
   refine ⟨g,hg,?_⟩
   funext i;unfold zeroV neg add;grind
 have hSub:∀x,S x→A0 x:=by
   intro x hx
   have h:=((shape_actual_symmetry normal off g x).mp hx).1
   refine ⟨add g x,h,?_⟩
   funext i;unfold neg add;grind
 have hWV:M.valid (Wet M A0 t):=by
   unfold A0
   rw[wet_translate M C hA]
   exact M.trans_valid _ _ hWet
 have hWetEq:M.vol (Wet M A0 t)=M.vol (Wet M C t):=by
   unfold A0
   rw[wet_translate M C hA,M.trans _ _ hWet]
 have hComp:M.vol A0≤power r (d+1)*M.vol S:=by rw[hA0V];exact hHi
 have hP:=wet_upper_power sup M A0 S hA0C hZ hSym hSub hA0 hSv (by rw[hA0V];exact hPos)
   (power r (d+1)) (power_positive r hr _) hComp t ht hWV
 rw[hA0V,hWetEq] at hP
 exact hP
end R141WetUpper
#print axioms R141WetUpper.wet_translate
#print axioms R141WetUpper.centroid_uniform_wet_upper

