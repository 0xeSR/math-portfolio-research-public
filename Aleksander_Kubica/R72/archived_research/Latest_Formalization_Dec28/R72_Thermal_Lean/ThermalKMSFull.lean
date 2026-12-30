import ThermalKMS
namespace ThermalKMSFull
open ThermalKMS Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem mul_comm (z w:C K):mul z w=mul w z:=by apply C_ext <;> unfold mul <;> grind
theorem conj_zero:conj (zero (K:=K))=zero:=by apply C_ext <;> unfold conj zero <;> grind
theorem conj_add (z w:C K):conj (add z w)=add (conj z) (conj w):=by apply C_ext <;> unfold conj add <;> grind
theorem scale_add (a:K)(z w:C K):scale a (add z w)=add (scale a z) (scale a w):=by apply C_ext <;> unfold scale add <;> grind
def csum : List (C K)→C K
 |[]=>zero
 |x::xs=>add x (csum xs)
theorem conj_sum (xs:List (C K)):conj (csum xs)=csum (xs.map conj):=by
 induction xs with
 |nil=>exact conj_zero
 |cons x xs ih=>simp only[csum,List.map_cons,conj_add,ih]
theorem scale_sum (a:K)(xs:List (C K)):scale a (csum xs)=csum (xs.map (scale a)):=by
 induction xs with
 |nil=>apply C_ext <;> unfold csum scale zero <;> grind
 |cons x xs ih=>simp only[csum,List.map_cons,scale_add,ih]
def filteredJump {I:Type}(f:I→I→K)(phase A:I→I→C K)(i j:I):C K:=
 scale (f i j) (mul (phase i j) (A i j))
theorem filtered_modular {I:Type}(p:I→K)(f:I→I→K)(phase A:I→I→C K)
 (hF:∀i j,f i j=p i/p j*f j i)(hP:∀i j,phase i j=conj (phase j i))
 (hA:∀i j,A i j=conj (A j i)):modularJump p (filteredJump f phase A):=by
 intro i j
 unfold filteredJump
 rw[conj_scale,conj_mul,←hP i j,←hA i j,scale_scale,←hF i j]
def rate {I:Type}(indices:List I)(J:I→I→C K)(i j:I):C K:=
 csum (indices.map (fun a=>mul (conj (J a i)) (J a j)))
theorem rate_hermitian {I:Type}(indices:List I)(J:I→I→C K)(i j:I):
 rate indices J i j=conj (rate indices J j i):=by
 unfold rate
 rw[conj_sum,List.map_map]
 apply congrArg csum
 apply List.map_congr_left
 intro a _
 simp only[Function.comp_apply,conj_mul,conj_conj]
 exact mul_comm _ _
def totalRate {I:Type}(indices:List I)(Js:List (I→I→C K))(i j:I):C K:=
 csum (Js.map (fun J=>rate indices J i j))
theorem totalRate_hermitian {I:Type}(indices:List I)(Js:List (I→I→C K))(i j:I):
 totalRate indices Js i j=conj (totalRate indices Js j i):=by
 unfold totalRate
 rw[conj_sum,List.map_map]
 apply congrArg csum
 apply List.map_congr_left
 intro J _
 exact rate_hermitian indices J i j
def totalGain {I:Type}(Js:List (I→I→C K))(i j a b:I):C K:=
 csum (Js.map (fun J=>gainCoeff J i j a b))
theorem totalGain_kms {I:Type}(p:I→K)(hp:∀i,0<p i)(Js:List (I→I→C K))
 (hJ:∀J,J∈Js→modularJump p J)(i j a b:I):
 scale (weight p i j) (totalGain Js i j a b)=scale (weight p a b) (conj (totalGain Js a b i j)):=by
 unfold totalGain
 rw[conj_sum,scale_sum,scale_sum,List.map_map,List.map_map,List.map_map]
 apply congrArg csum
 apply List.map_congr_left
 intro J hj
 simp only[Function.comp_apply]
 exact gain_kms_coeff p hp J (hJ J hj) i j a b
def leftCoeff {I:Type}[DecidableEq I](p:I→K)(R:I→I→C K)(i j a b:I):C K:=
 if b=j then conj (drift p R a i) else zero
def rightCoeff {I:Type}[DecidableEq I](p:I→K)(R:I→I→C K)(i j a b:I):C K:=
 if a=i then drift p R b j else zero
theorem leftCoeff_kms {I:Type}[DecidableEq I](p:I→K)(hp:∀i,0<p i)(R:I→I→C K)
 (hR:∀i j,R i j=conj (R j i))(i j a b:I):
 scale (weight p i j) (leftCoeff p R i j a b)=scale (weight p a b) (conj (leftCoeff p R a b i j)):=by
 unfold leftCoeff
 by_cases h:b=j
 · subst b
   rw[if_pos rfl,if_pos rfl,conj_conj]
   exact weighted_left_drift p hp R hR i j a
 · rw[if_neg h,if_neg (Ne.symm h),conj_zero]
   apply C_ext <;> unfold scale zero <;> grind
theorem rightCoeff_kms {I:Type}[DecidableEq I](p:I→K)(hp:∀i,0<p i)(R:I→I→C K)
 (hR:∀i j,R i j=conj (R j i))(i j a b:I):
 scale (weight p i j) (rightCoeff p R i j a b)=scale (weight p a b) (conj (rightCoeff p R a b i j)):=by
 unfold rightCoeff
 by_cases h:a=i
 · subst a
   rw[if_pos rfl,if_pos rfl]
   exact weighted_right_drift p hp R hR i j b
 · rw[if_neg h,if_neg (Ne.symm h),conj_zero]
   apply C_ext <;> unfold scale zero <;> grind
def genCoeff {I:Type}[DecidableEq I](indices:List I)(p:I→K)(Js:List (I→I→C K))(i j a b:I):C K:=
 add (totalGain Js i j a b)
   (scale (-1) (add (leftCoeff p (totalRate indices Js) i j a b) (rightCoeff p (totalRate indices Js) i j a b)))
theorem generator_kms_coeff {I:Type}[DecidableEq I](indices:List I)(p:I→K)(hp:∀i,0<p i)
 (Js:List (I→I→C K))(hJ:∀J,J∈Js→modularJump p J)(i j a b:I):
 scale (weight p i j) (genCoeff indices p Js i j a b)=scale (weight p a b) (conj (genCoeff indices p Js a b i j)):=by
 let R:=totalRate indices Js
 have hR:=totalRate_hermitian indices Js
 have hG:=totalGain_kms p hp Js hJ i j a b
 have hL:=leftCoeff_kms p hp R hR i j a b
 have hRt:=rightCoeff_kms p hp R hR i j a b
 have g1:=congrArg C.re hG
 have g2:=congrArg C.im hG
 have l1:=congrArg C.re hL
 have l2:=congrArg C.im hL
 have r1:=congrArg C.re hRt
 have r2:=congrArg C.im hRt
 simp only[scale,conj] at g1 g2 l1 l2 r1 r2
 apply C_ext
 · change (scale (weight p i j) (add (totalGain Js i j a b) (scale (-1) (add (leftCoeff p R i j a b) (rightCoeff p R i j a b))))).re=_
   change _=(scale (weight p a b) (conj (add (totalGain Js a b i j) (scale (-1) (add (leftCoeff p R a b i j) (rightCoeff p R a b i j)))))).re
   simp only[scale,conj,add]
   grind
 · change (scale (weight p i j) (add (totalGain Js i j a b) (scale (-1) (add (leftCoeff p R i j a b) (rightCoeff p R i j a b))))).im=_
   change _=(scale (weight p a b) (conj (add (totalGain Js a b i j) (scale (-1) (add (leftCoeff p R a b i j) (rightCoeff p R a b i j)))))).im
   simp only[scale,conj,add]
   grind
end ThermalKMSFull
#print axioms ThermalKMSFull.filtered_modular
#print axioms ThermalKMSFull.totalRate_hermitian
#print axioms ThermalKMSFull.generator_kms_coeff

