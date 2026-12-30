import R141PoissonCovariance
namespace R141Stein
open Lean.Grind R141Admissible R141L2 R141Standardize R141Wasserstein R141PoissonCovariance
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def fourth {Ω:Type}(P:Expectation Ω K)(f:Ω→K):K:=second P (square f)
theorem second_from_fourth {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f)(A:K)(_hA:0≤A)
 (h4:fourth P f≤(A*A)*(A*A)):second P f≤A*A:=by
 have hh:=mean_square_bound P (square f) (P.mul _ _ hf hf) (A*A) (sq_nonneg A) h4
 exact hh.1
theorem product_second_fourth {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (A B:K)(_hA:0≤A)(_hB:0≤B)(hf4:fourth P f≤(A*A)*(A*A))(hg4:fourth P g≤(B*B)*(B*B)):
 second P (fun ω=>f ω*g ω)≤(A*B)*(A*B):=by
 have hh:=(cross_bound P (square f) (square g) (P.mul _ _ hf hf) (P.mul _ _ hg hg)
    (A*A) (B*B) (sq_nonneg A) (sq_nonneg B) hf4 hg4).1
 have he:second P (fun ω=>f ω*g ω)=cross P (square f) (square g):=by
   unfold second cross square;congr 1;funext ω;grind
 rw[he]
 have he2:(A*B)*(A*B)=A*A*(B*B):=by grind
 rwa[he2]
theorem product_diff_second {Ω:Type}(P:Expectation Ω K)(f g df dg:Ω→K)
 (hf:P.valid f)(hg:P.valid g)(hdf:P.valid df)(hdg:P.valid dg)
 (A B:K)(hA:0≤A)(hB:0≤B)
 (hf4:fourth P f≤(A*A)*(A*A))(hg4:fourth P g≤(A*A)*(A*A))
 (hdf4:fourth P df≤(B*B)*(B*B))(hdg4:fourth P dg≤(B*B)*(B*B)):
 second P (fun ω=>(f ω+df ω)*(g ω+dg ω)-f ω*g ω)≤
   (2*A*B+B*B)*(2*A*B+B*B):=by
 have h1:=product_second_fourth P df g hdf hg B A hB hA hdf4 hg4
 have h2:=product_second_fourth P f dg hf hdg A B hA hB hf4 hdg4
 have h3:=product_second_fourth P df dg hdf hdg B B hB hB hdf4 hdg4
 have hab:0≤A*B:=OrderedRing.mul_nonneg hA hB
 have hba:0≤B*A:=OrderedRing.mul_nonneg hB hA
 have hbb:0≤B*B:=OrderedRing.mul_nonneg hB hB
 have hv1:=P.mul _ _ hdf hg
 have hv2:=P.mul _ _ hf hdg
 have hv3:=P.mul _ _ hdf hdg
 have h12:=triangle_second P _ _ hv1 hv2 (B*A) (A*B) hba hab h1 h2
 have h123:=triangle_second P _ _ (P.add _ _ hv1 hv2) hv3 (B*A+A*B) (B*B) (by grind) hbb h12 h3
 have he:(fun ω=>df ω*g ω+f ω*dg ω+df ω*dg ω)=
   (fun ω=>(f ω+df ω)*(g ω+dg ω)-f ω*g ω):=by funext ω;grind
 rw[he] at h123
 have he2:B*A+A*B+B*B=2*A*B+B*B:=by grind
 rwa[he2] at h123
theorem product_diff_second_three {Ω:Type}(P:Expectation Ω K)(f g df dg:Ω→K)
 (hf:P.valid f)(hg:P.valid g)(hdf:P.valid df)(hdg:P.valid dg)
 (A B:K)(hA:0≤A)(hB:0≤B)(hBA:B≤A)
 (hf4:fourth P f≤(A*A)*(A*A))(hg4:fourth P g≤(A*A)*(A*A))
 (hdf4:fourth P df≤(B*B)*(B*B))(hdg4:fourth P dg≤(B*B)*(B*B)):
 second P (fun ω=>(f ω+df ω)*(g ω+dg ω)-f ω*g ω)≤(3*A*B)*(3*A*B):=by
 have h1:=product_diff_second P f g df dg hf hg hdf hdg A B hA hB hf4 hg4 hdf4 hdg4
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hBA hB
 have hab:=OrderedRing.mul_nonneg hA hB
 have hbb:=OrderedRing.mul_nonneg hB hB
 have hm:2*A*B+B*B≤3*A*B:=by grind
 have hm1:=OrderedRing.mul_le_mul_of_nonneg_right hm (show 0≤2*A*B+B*B by grind)
 have hm2:=OrderedRing.mul_le_mul_of_nonneg_left hm (show 0≤3*A*B by grind)
 have he:(3*A*B)*(2*A*B+B*B)=(2*A*B+B*B)*(3*A*B):=by grind
 rw[he] at hm2
 grind
theorem remainder_cross {Ω:Type}(P:Expectation Ω K)(D T R:Ω→K)
 (hD:P.valid D)(hT:P.valid T)(hR:P.valid R)(A C:K)(hA:0≤A)(hC:0≤C)
 (hD4:fourth P D≤(A*A)*(A*A))(hT4:fourth P T≤(A*A)*(A*A))
 (hR2:∀ω,R ω*R ω≤(C*C)*(D ω*D ω))
 (hR4:∀ω,R ω*R ω≤(C*C)*((D ω*D ω)*(D ω*D ω))):
 (cross P R T≤C*(A*A)∧-(C*(A*A))≤cross P R T)∧
 (cross P R T≤C*(A*A*A)∧-(C*(A*A*A))≤cross P R T):=by
 have hD2:=second_from_fourth P D hD A hA hD4
 have hT2:=second_from_fourth P T hT A hA hT4
 have hRD:=P.monotone (square R) (fun ω=>(C*C)*(D ω*D ω)) (P.mul _ _ hR hR)
   (P.scale (C*C) _ (P.mul _ _ hD hD)) hR2
 have hRD4:=P.monotone (square R) (fun ω=>(C*C)*((D ω*D ω)*(D ω*D ω)))
   (P.mul _ _ hR hR) (P.scale (C*C) _ (P.mul _ _ (P.mul _ _ hD hD) (P.mul _ _ hD hD))) hR4
 rw[P.linear_scale _ _ (P.mul _ _ hD hD)] at hRD
 rw[P.linear_scale _ _ (P.mul _ _ (P.mul _ _ hD hD) (P.mul _ _ hD hD))] at hRD4
 change second P R≤(C*C)*second P D at hRD
 change second P R≤(C*C)*fourth P D at hRD4
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hD2 (sq_nonneg C)
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hD4 (sq_nonneg C)
 unfold sq at h2 h4
 have hCA:0≤C*A:=OrderedRing.mul_nonneg hC hA
 have hCAA:0≤C*(A*A):=OrderedRing.mul_nonneg hC (sq_nonneg A)
 have hR2':second P R≤(C*A)*(C*A):=by
   have he:(C*A)*(C*A)=(C*C)*(A*A):=by grind
   rw[he];grind
 have hR4':second P R≤(C*(A*A))*(C*(A*A)):=by
   have he:(C*(A*A))*(C*(A*A))=(C*C)*((A*A)*(A*A)):=by grind
   rw[he];grind
 have hh1:=cross_bound P R T hR hT (C*A) A hCA hA hR2' hT2
 have hh2:=cross_bound P R T hR hT (C*(A*A)) A hCAA hA hR4' hT2
 have he:C*A*A=C*(A*A):=by grind
 have he2:C*(A*A)*A=C*(A*A*A):=by grind
 rw[he] at hh1;rw[he2] at hh2
 exact ⟨hh1,hh2⟩
end R141Stein
#print axioms R141Stein.second_from_fourth
#print axioms R141Stein.product_second_fourth
#print axioms R141Stein.product_diff_second
#print axioms R141Stein.product_diff_second_three
#print axioms R141Stein.remainder_cross
