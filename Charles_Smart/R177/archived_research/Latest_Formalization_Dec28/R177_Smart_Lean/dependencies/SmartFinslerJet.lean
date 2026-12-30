import SmartFinslerCone
namespace SmartFinslerJet
open Lean.Grind SmartFinsler SmartFinslerCone
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def quad {n:Nat}(A:Fin n→Fin n→K)(q:V (K:=K) n):K:=
 sumV (fun i=>sumV (fun j=>q i*A i j*q j))
def blockQuad {n:Nat}(A:Fin n→Fin n→K)(b q:V (K:=K) n)(c h:K):K:=
 quad A q+2*h*dot b q+c*h*h
def schur {n:Nat}(A:Fin n→Fin n→K)(b:V (K:=K) n)(c η:K):Fin n→Fin n→K:=
 fun i j=>A i j-b i*b j*(c+η)⁻¹
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem quad_schur {n:Nat}(A:Fin n→Fin n→K)(b q:V (K:=K) n)(c η:K):
 quad (schur A b c η) q=quad A q-dot b q*dot b q*(c+η)⁻¹:=by
 unfold quad schur dot
 have he:(fun i:Fin n=>sumV (fun j:Fin n=>q i*(A i j-b i*b j*(c+η)⁻¹)*q j)) =
  fun i=>sumV (fun j=>q i*A i j*q j)+(-(q i*b i*(c+η)⁻¹))*sumV (fun j=>b j*q j):=by
   funext i
   have hh:(fun j:Fin n=>q i*(A i j-b i*b j*(c+η)⁻¹)*q j)=
       fun j=>q i*A i j*q j+(-(q i*b i*(c+η)⁻¹))*(b j*q j):=by funext j;grind
   rw[hh,sum_add,sum_scale]
 rw[he,sum_add]
 have hh:(fun i:Fin n=>-(q i*b i*(c+η)⁻¹)*sumV (fun j=>b j*q j))=
         fun i=> (-(c+η)⁻¹*sumV (fun j=>b j*q j))*(b i*q i):=by funext i;grind
 rw[hh,sum_scale]
 grind
theorem square_nonneg (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hn:0≤ -x:=by grind
   have h2:=OrderedRing.mul_nonneg hn hn
   grind
theorem block_from_schur {n:Nat}(A:Fin n→Fin n→K)(b q:V (K:=K) n)(c η h:K)
 (hc:0≤c)(hη:0<η)(hq:0≤quad (schur A b c η) q):
 0≤blockQuad A b q c h+η*h*h:=by
 rw[quad_schur] at hq
 have hp:0<c+η:=by grind
 have hi:0≤(c+η)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have he:(c+η)*(c+η)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hh:=OrderedRing.mul_nonneg hi (square_nonneg (dot b q+(c+η)*h))
 have heq:(c+η)⁻¹*((dot b q+(c+η)*h)*(dot b q+(c+η)*h)) = 
   dot b q*dot b q*(c+η)⁻¹+2*h*dot b q+(c+η)*h*h:=by grind
 rw[heq] at hh
 unfold blockQuad
 grind
theorem lifted_test {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm δ J)(p:V (K:=K) n)(hp:ball p)
 (hn:δ*norm p 1≤1+H p)
 (A:Fin n→Fin n→K)(b:V (K:=K) n)(c:K)(hc:0≤c)
 (hsub:∀η,0<η→∃q,Subgrad H p q∧0≤quad (schur A b c η) q)
 (M B:K)(hB:0≤B)(hbound:∀q,Subgrad H p q→(1+H p-dot q p)*(1+H p-dot q p)≤B)
 (hmax:(∀q h,LiftedSubgrad J p q 1 h→blockQuad A b q c h≤M) ∧
    ∃q h,LiftedSubgrad J p q 1 h∧blockQuad A b q c h=M):
 ∃q h,LiftedSubgrad J p q 1 h∧0≤blockQuad A b q c h:=by
 have hM:0≤M:=by
   by_cases hm:0≤M
   · exact hm
   · let η:K:=(-M)*(2*(B+1))⁻¹
     have hpos:0<2*(B+1):=by grind
     have hi:0<(2*(B+1))⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hpos
     have hη:0<η:=OrderedRing.mul_pos (by grind) hi
     obtain ⟨q,hq,hquad⟩:=hsub η hη
     let h:=1+H p-dot q p
     have hg:LiftedSubgrad J p q 1 h:=lift_subgradient H ball norm δ J hJ p q hp hn hq
     have hlow:=block_from_schur A b q c η h hc hη hquad
     have hup:=hmax.1 q h hg
     have hb: h*h≤B:=hbound q hq
     have hh:=OrderedRing.mul_le_mul_of_nonneg_left hb (show 0≤η by grind)
     have hh':η*h*h≤η*B:=by
       have he:η*h*h=η*(h*h):=by grind
       rw[he];exact hh
     have he:η*(2*(B+1))=-M:=by
       unfold η
       have hh:(2*(B+1))*(2*(B+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
       grind
     have he':η*B<η*(2*(B+1)):=OrderedRing.mul_lt_mul_of_pos_left (by grind) hη
     grind
 obtain ⟨q,h,hq,he⟩:=hmax.2
 exact ⟨q,h,hq,by rw[he];exact hM⟩
end SmartFinslerJet
#print axioms SmartFinslerJet.quad_schur
#print axioms SmartFinslerJet.square_nonneg
#print axioms SmartFinslerJet.block_from_schur
#print axioms SmartFinslerJet.lifted_test
