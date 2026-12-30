import Std
namespace ThermalKMS
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure C (K:Type) where
 re:K
 im:K
def conj (z:C K):C K:=⟨z.re,-z.im⟩
def scale (a:K)(z:C K):C K:=⟨a*z.re,a*z.im⟩
def mul (z w:C K):C K:=⟨z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re⟩
def add (z w:C K):C K:=⟨z.re+w.re,z.im+w.im⟩
def timesI (z:C K):C K:=⟨-z.im,z.re⟩
def zero :C K:=⟨0,0⟩
theorem C_ext {z w:C K}(h1:z.re=w.re)(h2:z.im=w.im):z=w:=by cases z;cases w;simp_all
theorem conj_conj (z:C K):conj (conj z)=z:=by apply C_ext <;> unfold conj <;> grind
theorem conj_scale (a:K)(z:C K):conj (scale a z)=scale a (conj z):=by apply C_ext <;> unfold conj scale <;> grind
theorem conj_mul (z w:C K):conj (mul z w)=mul (conj z) (conj w):=by apply C_ext <;> unfold conj mul <;> grind
theorem mul_scale (a b:K)(z w:C K):mul (scale a z) (scale b w)=scale (a*b) (mul z w):=by apply C_ext <;> unfold mul scale <;> grind
theorem scale_scale (a b:K)(z:C K):scale a (scale b z)=scale (a*b) z:=by apply C_ext <;> unfold scale <;> grind
theorem scale_one (z:C K):scale 1 z=z:=by apply C_ext <;> unfold scale <;> grind
theorem scale_zero (z:C K):scale 0 z=zero:=by apply C_ext <;> unfold scale zero <;> grind
def gainCoeff {I:Type}(J:I→I→C K)(i j a b:I):C K:=mul (conj (J a i)) (J b j)
def modularJump {I:Type}(p:I→K)(J:I→I→C K):Prop:=∀i j,J i j=scale (p i/p j) (conj (J j i))
def weight {I:Type}(p:I→K)(i j:I):K:=p i*p j
theorem gain_kms_coeff {I:Type}(p:I→K)(hp:∀i,0<p i)(J:I→I→C K)(hJ:modularJump p J)(i j a b:I):
 scale (weight p i j) (gainCoeff J i j a b)=
 scale (weight p a b) (conj (gainCoeff J a b i j)):=by
 unfold gainCoeff weight
 have ha:=hJ a i
 have hb:=hJ b j
 rw[ha,hb,conj_scale,conj_conj,mul_scale,scale_scale,conj_mul,conj_conj]
 have hi:p i≠0:=by have h:=hp i;grind
 have hj:p j≠0:=by have h:=hp j;grind
 have h:(p i*p j)*(p a/p i*(p b/p j))=p a*p b:=by grind
 rw[h]
def tcoef (pi pj:K):K:=(pj-pi)/(pj+pi)
def correction {I:Type}(p:I→K)(R:I→I→C K)(i j:I):C K:=scale (tcoef (p i) (p j)/2) (timesI (R i j))
def drift {I:Type}(p:I→K)(R:I→I→C K)(i j:I):C K:=add (scale (1/2) (R i j)) (timesI (correction p R i j))
theorem tcoef_odd (pi pj:K):tcoef pi pj= -tcoef pj pi:=by unfold tcoef;grind
theorem correction_hermitian {I:Type}(p:I→K)(R:I→I→C K)(hR:∀i j,R i j=conj (R j i))(i j:I):
 correction p R i j=conj (correction p R j i):=by
 unfold correction
 have ht:=tcoef_odd (p i) (p j)
 have h:=hR i j
 rw[h]
 apply C_ext <;> unfold scale conj timesI <;> grind
theorem drift_formula {I:Type}(p:I→K)(hp:∀i,0<p i)(R:I→I→C K)(i j:I):
 drift p R i j=scale (p i/(p i+p j)) (R i j):=by
 have hi:=hp i
 have hj:=hp j
 have hne:p i+p j≠0:=by grind
 have hne':p j+p i≠0:=by grind
 have ht:(1:K)/2-tcoef (p i) (p j)/2=p i/(p i+p j):=by unfold tcoef;grind
 apply C_ext <;> unfold drift correction add scale timesI <;> grind
theorem drift_modular {I:Type}(p:I→K)(hp:∀i,0<p i)(R:I→I→C K)(hR:∀i j,R i j=conj (R j i))(i j:I):
 conj (drift p R j i)=scale (p j/p i) (drift p R i j):=by
 rw[drift_formula p hp R j i,drift_formula p hp R i j,conj_scale,←hR i j,scale_scale]
 have hi:p i≠0:=by have h:=hp i;grind
 have hj:p i+p j≠0:=by have h:=hp i;have h':=hp j;grind
 have he:p j/(p j+p i)=p j/p i*(p i/(p i+p j)):=by grind
 rw[he]
theorem weighted_left_drift {I:Type}(p:I→K)(hp:∀i,0<p i)(R:I→I→C K)(hR:∀i j,R i j=conj (R j i))(i j a:I):
 scale (weight p i j) (conj (drift p R a i))=
 scale (weight p a j) (drift p R i a):=by
 rw[drift_modular p hp R hR i a,scale_scale]
 unfold weight
 have hi:p i≠0:=by have h:=hp i;grind
 have he:p i*p j*(p a/p i)=p a*p j:=by grind
 rw[he]
theorem weighted_right_drift {I:Type}(p:I→K)(hp:∀i,0<p i)(R:I→I→C K)(hR:∀i j,R i j=conj (R j i))(i j b:I):
 scale (weight p i j) (drift p R b j)=
 scale (weight p i b) (conj (drift p R j b)):=by
 rw[drift_modular p hp R hR b j,scale_scale]
 unfold weight
 have hb:p b≠0:=by have h:=hp b;grind
 have he:p i*p b*(p j/p b)=p i*p j:=by grind
 rw[he]
end ThermalKMS
#print axioms ThermalKMS.gain_kms_coeff
#print axioms ThermalKMS.correction_hermitian
#print axioms ThermalKMS.drift_modular
#print axioms ThermalKMS.weighted_left_drift
#print axioms ThermalKMS.weighted_right_drift

