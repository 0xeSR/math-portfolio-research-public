import BandCurvature
namespace BandResolvent
open Lean.Grind BandCurvature
set_option autoImplicit false
set_option linter.unusedVariables false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem inv_pos (a:K)(ha:0<a):0<a⁻¹:=by
 have he:=Field.mul_inv_cancel (show a≠0 by grind)
 by_cases h:0<a⁻¹
 · exact h
 · have h1:a⁻¹≤0:=by grind
   have h2:=OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0≤a by grind) h1
   grind
def kernel (eta x:K):K:=eta*(x*x+eta*eta)⁻¹
theorem kernel_compare (eta b x:K)(he:0<eta)(hb:0<b)
 (hgap:b*b≤x*x):
 kernel eta x≤2*eta*b⁻¹*kernel b x:=by
 let D1:=x*x+eta*eta
 let D2:=x*x+b*b
 have he2:=OrderedRing.mul_pos he he
 have hb2:=OrderedRing.mul_pos hb hb
 have hx:=sq_nonneg x
 have hD1:0<D1:=by dsimp[D1];grind
 have hD2:0<D2:=by dsimp[D2];grind
 have h1:D2≤2*D1:=by dsimp[D1,D2];grind
 have hI1:=inv_pos D1 hD1
 have hI2:=inv_pos D2 hD2
 have hcan1:=Field.mul_inv_cancel (show D1≠0 by grind)
 have hcan2:=Field.mul_inv_cancel (show D2≠0 by grind)
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right h1 (show 0≤D1⁻¹*D2⁻¹ by exact OrderedRing.mul_nonneg (by grind) (by grind))
 have hEq1:D2*(D1⁻¹*D2⁻¹)=D1⁻¹*(D2*D2⁻¹):=by grind
 have hEq2:2*D1*(D1⁻¹*D2⁻¹)=2*D2⁻¹*(D1*D1⁻¹):=by grind
 rw[hEq1,hEq2,hcan1,hcan2] at hmul
 have h2:D1⁻¹≤2*D2⁻¹:=by grind
 have hM:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤eta by grind)
 have hcanb:=Field.mul_inv_cancel (show b≠0 by grind)
 have hR:2*eta*b⁻¹*(b*D2⁻¹)=eta*(2*D2⁻¹)*(b*b⁻¹):=by grind
 change eta*D1⁻¹≤2*eta*b⁻¹*(b*D2⁻¹)
 rw[hR,hcanb]
 grind
def spectralSum (eta:K):List K→K
 | []=>0
 | x::xs=>kernel eta x+spectralSum eta xs
theorem sum_compare (eta b:K)(he:0<eta)(hb:0<b)(xs:List K)
 (hgap:∀x∈xs,b*b≤x*x):
 spectralSum eta xs≤2*eta*b⁻¹*spectralSum b xs:=by
 induction xs with
 | nil=>simp[spectralSum];grind
 | cons x xs ih=>
   have hx:=kernel_compare eta b x he hb (hgap x (by simp))
   have hh:=ih (by intro y hy; exact hgap y (by simp[hy]))
   simp only[spectralSum]
   have hd:2*eta*b⁻¹*(kernel b x+spectralSum b xs)=2*eta*b⁻¹*kernel b x+2*eta*b⁻¹*spectralSum b xs:=by grind
   rw[hd]
   grind
#print axioms BandResolvent.kernel_compare
#print axioms BandResolvent.sum_compare
end BandResolvent
