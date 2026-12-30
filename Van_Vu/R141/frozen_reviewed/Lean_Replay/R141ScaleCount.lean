import R141CapNet
namespace R141ScaleCount
open Lean.Grind R141Polar R141Packing R141WeightedNorm R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
theorem count_integral_lower {Ω:Type}{m:Nat}(P:Volume Ω K)(Wet:Ω→Prop)(D C:Fin m→Ω→Prop)
 (hWet:P.valid (indicator Wet))(hD:∀i,P.valid (indicator (D i)))(hC:∀i,P.valid (indicator (C i)))
 (hsub:∀i x,C i x→Wet x∧D i x)(l:K)(hl:∀i,l≤vol P (C i)):
 (m:K)*l≤P.I (fun x=>indicator Wet x*countSet (K:=K) D x):=by
 have hterm:∀i:Fin m,P.valid (fun x=>indicator (K:=K) Wet x*indicator (D i) x):=fun i=>P.mul _ _ hWet (hD i)
 have h1:∀i,vol P (C i)≤P.I (fun x=>indicator Wet x*indicator (D i) x):=by
   intro i
   apply P.monotone _ _ (hC i) (hterm i)
   intro x
   classical
   by_cases h:C i x
   · rw[ind_eq_one _ _ h,ind_eq_one _ _ (hsub i x h).1,ind_eq_one _ _ (hsub i x h).2];grind
   · rw[ind_eq_zero _ _ h];exact OrderedRing.mul_nonneg (ind_pos Wet x) (ind_pos (D i) x)
 have hs:=sum_le (fun _:Fin m=>l) (fun i=>P.I (fun x=>indicator Wet x*indicator (D i) x))
   (fun i=>by have hh:=hl i;have hh2:=h1 i;grind)
 rw[sum_const,←finite_sum_integral P _ hterm] at hs
 have he:(fun x=>sumV (fun i=>indicator Wet x*indicator (D i) x))=
    (fun x=>indicator Wet x*countSet (K:=K) D x):=by funext x;rw[sumV_scale];rfl
 rwa[he] at hs
theorem wet_scale_count {Ω:Type}{m:Nat}(P:Volume Ω K)(Wet:Ω→Prop)(D C:Fin m→Ω→Prop)
 (hWet:P.valid (indicator Wet))(hD:∀i,P.valid (indicator (D i)))(hC:∀i,P.valid (indicator (C i)))
 (hsub:∀i x,C i x→Wet x∧D i x)(t s M:K)(ht:0<t)(hs:0≤s)(hM:0≤M)
 (hl:∀i,t*(2:K)⁻¹≤vol P (C i))
 (hL2:P.I (fun x=>countSet (K:=K) D x*countSet D x)≤M*(m:K)*s):
 (m:K)≤4*M*vol P Wet*s*(t*t)⁻¹:=by
 have hm:=R141AdmissibleCoupling.nat_nonneg (K:=K) m
 have hWetNonneg:=vol_nonneg P Wet hWet
 have h2:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hi:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hvCount:=finite_sum_valid P.toDomain (fun i=>indicator (D i)) hD
 have hwet2:energy P (fun _=>1) (indicator Wet)=vol P Wet:=by
   unfold energy vol
   congr 1;funext x
   classical
   by_cases h:Wet x
   · rw[ind_eq_one _ _ h];grind
   · rw[ind_eq_zero _ _ h];grind
 have hcount2:energy P (fun _=>1) (countSet D)=P.I (fun x=>countSet D x*countSet D x):=by
   unfold energy;congr 1;funext x;grind
 have hcross:bilinear P (fun _=>1) (indicator Wet) (countSet D)=P.I (fun x=>indicator Wet x*countSet D x):=by
   unfold bilinear;congr 1;funext x;grind
 have hcs:=weighted_cauchy P (fun _=>1) (indicator Wet) (countSet D) (P.const 1) hWet hvCount (fun _=>by grind)
 rw[hwet2,hcount2,hcross] at hcs
 have hlo:=count_integral_lower P Wet D C hWet hD hC hsub (t*(2:K)⁻¹) hl
 have hlow0:0≤(m:K)*(t*(2:K)⁻¹):=OrderedRing.mul_nonneg hm (OrderedRing.mul_nonneg (by grind) hi)
 have hI0:0≤P.I (fun x=>indicator Wet x*countSet D x):=by grind
 have hh1:=OrderedRing.mul_le_mul_of_nonneg_right hlo hlow0
 have hh2:=OrderedRing.mul_le_mul_of_nonneg_left hlo hI0
 have heq:P.I (fun x=>indicator Wet x*countSet D x)*((m:K)*(t*(2:K)⁻¹))=
      ((m:K)*(t*(2:K)⁻¹))*P.I (fun x=>indicator Wet x*countSet D x):=by grind
 rw[heq] at hh2
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hL2 hWetNonneg
 have hsq:((m:K)*(t*(2:K)⁻¹))*((m:K)*(t*(2:K)⁻¹))≤vol P Wet*(M*(m:K)*s):=by grind
 have hT:0≤t*t:=sq_nonneg t
 have hTi:0≤(t*t)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr hT
 have hzero:0≤4*M*vol P Wet*s*(t*t)⁻¹:=
   OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hM) hWetNonneg) hs) hTi
 by_cases hz:(m:K)=0
 · rw[hz];exact hzero
 · have hmpos:0<(m:K):=by grind
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left hsq (show 0≤(4:K) by grind)
   have he1:4*(((m:K)*(t*(2:K)⁻¹))*((m:K)*(t*(2:K)⁻¹)))=(m:K)*((m:K)*(t*t)):=by grind
   have he2:4*(vol P Wet*(M*(m:K)*s))=(m:K)*(4*M*vol P Wet*s):=by grind
   rw[he1,he2] at h4
   have hh: (m:K)*(t*t)≤4*M*vol P Wet*s:=(Field.IsOrdered.mul_le_mul_iff_of_pos_left hmpos).1 h4
   apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ (OrderedRing.mul_pos ht ht)).2
   exact hh
end R141ScaleCount
#print axioms R141ScaleCount.count_integral_lower
#print axioms R141ScaleCount.wet_scale_count
