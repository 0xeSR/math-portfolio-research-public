import HomogenizationLog
namespace HomogenizationSigns
open Lean.Grind HomogenizationLog
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p
structure ExpData (K:Type) [Mul K] [Add K] [Neg K] [LE K] [LT K] [OfNat K 0] [OfNat K 1] [OfNat K 2] where
 exp : K→K
 h : K
 half : 2*h=1
 zero : exp 0=1
 add : ∀a b,exp (a+b)=exp a*exp b
 pos : ∀a,0<exp a
 mono : ∀a b,a≤b→exp a≤exp b
 cosh : ∀x,exp x+exp (-x)≤2*exp (h*x*x)
def sums : List K→List K
 | []=>[0]
 | w::l=>(sums l).map (fun t=>w+t)++(sums l).map (fun t=>-w+t)
def energy : List K→K
 | []=>0
 | w::l=>w*w+energy l
def eSum (E:ExpData K)(lam:K):List K→K
 | []=>0
 | t::l=>E.exp (lam*t)+eSum E lam l
theorem eSum_append (E:ExpData K)(lam:K)(l m:List K):
 eSum E lam (l++m)=eSum E lam l+eSum E lam m:=by
 induction l with
 | nil=>simp[eSum];grind
 | cons t l ih=>simp only[List.cons_append,eSum,ih];grind
theorem eSum_shift (E:ExpData K)(lam w:K)(l:List K):
 eSum E lam (l.map (fun t=>w+t))=E.exp (lam*w)*eSum E lam l:=by
 induction l with
 | nil=>simp[eSum];grind
 | cons t l ih=>
   have he:lam*(w+t)=lam*w+lam*t:=by grind
   simp only[List.map_cons,eSum,he,E.add,ih]
   grind
theorem eSum_nonneg (E:ExpData K)(lam:K)(l:List K):0≤eSum E lam l:=by
 induction l with
 | nil=>simp[eSum]
 | cons t l ih=>have hp:=E.pos (lam*t);simp only[eSum];grind
theorem sums_count (l:List K):(sums l).length=2^l.length:=by
 induction l with
 | nil=>simp[sums]
 | cons t l ih=>simp[sums,ih,Nat.pow_succ];omega
theorem mgf_bound (E:ExpData K)(lam:K)(l:List K):
 eSum E lam (sums l)≤C (K:=K) (2^l.length)*E.exp (E.h*lam*lam*energy l):=by
 induction l with
 | nil=>
   simp[sums,eSum,energy,C_one]
   grind
 | cons w l ih=>
   have h1:=E.cosh (lam*w)
   have hN:=eSum_nonneg E lam (sums l)
   have h2:=OrderedRing.mul_le_mul_of_nonneg_right h1 hN
   have hP:0≤2*E.exp (E.h*(lam*w)*(lam*w)):=OrderedRing.mul_nonneg (by grind) (by have h:=E.pos (E.h*(lam*w)*(lam*w));grind)
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left ih hP
   have he:lam*(-w)= -(lam*w):=by grind
   have hEq:eSum E lam (sums (w::l))=(E.exp (lam*w)+E.exp (-(lam*w)))*eSum E lam (sums l):=by
     simp only[sums,eSum_append,eSum_shift,he];grind
   rw[hEq]
   calc
     _ ≤ (2*E.exp (E.h*(lam*w)*(lam*w)))*eSum E lam (sums l):=h2
     _ ≤ (2*E.exp (E.h*(lam*w)*(lam*w)))*(C (2^l.length)*E.exp (E.h*lam*lam*energy l)):=h3
     _ = _ := by
       have h4:E.h*lam*lam*energy (w::l)=E.h*(lam*w)*(lam*w)+E.h*lam*lam*energy l:=by simp only[energy];grind
       simp only[List.length_cons,Nat.pow_succ,C_mul,h4,E.add]
       have h5:C (K:=K) 2=2:=by have h:=C_add (K:=K) 1 1;rw[C_one] at h;grind
       rw[h5]
       grind
noncomputable def tailCount (T:K):List K→Nat
 | []=>0
 | w::l=>(if T≤w then 1 else 0)+tailCount T l
theorem markov_count (E:ExpData K)(lam T:K)(hlam:0≤lam)(l:List K):
 C (K:=K) (tailCount T l)*E.exp (lam*T)≤eSum E lam l:=by
 induction l with
 | nil=>simp[tailCount,eSum,C_zero];grind
 | cons w l ih=>
   by_cases h:T≤w
   · have h1:=OrderedRing.mul_le_mul_of_nonneg_left h hlam
     have h2:=E.mono (lam*T) (lam*w) h1
     simp only[tailCount,if_pos h,C_add,C_one,eSum]
     grind
   · have hp:=E.pos (lam*w)
     simp only[tailCount,if_neg h,Nat.zero_add,eSum]
     grind
theorem finite_sign_tail (E:ExpData K)(lam T:K)(hlam:0≤lam)(l:List K):
 C (K:=K) (tailCount T (sums l))*E.exp (lam*T)≤C (2^l.length)*E.exp (E.h*lam*lam*energy l):=by
 have h1:=markov_count E lam T hlam (sums l)
 have h2:=mgf_bound E lam l
 grind
theorem finite_hoeffding (E:ExpData K)(lam T P:K)(hlam:0≤lam)(l:List K)
 (hopt:lam*energy l=T)(hP:P*C (2^l.length)=C (tailCount T (sums l))):
 P≤E.exp (-(E.h*lam*T)):=by
 have h:=finite_sign_tail E lam T hlam l
 rw[←hP] at h
 have hz:0<C (K:=K) (2^l.length):=C_pos _ (Nat.pow_pos (by decide))
 have h1:P*E.exp (lam*T)≤E.exp (E.h*lam*lam*energy l):=by
   by_cases he:P*E.exp (lam*T)≤E.exp (E.h*lam*lam*energy l)
   · exact he
   · have ht:0<P*E.exp (lam*T)-E.exp (E.h*lam*lam*energy l):=by grind
     have hp:=OrderedRing.mul_pos hz ht
     grind
 have h2:E.h*lam*lam*energy l=E.h*lam*T:=by grind
 rw[h2] at h1
 have h3:E.exp (-(E.h*lam*T))*E.exp (lam*T)=E.exp (E.h*lam*T):=by
   rw[←E.add]
   have ht:-(E.h*lam*T)+lam*T=E.h*lam*T:=by have he:=E.half;grind
   rw[ht]
 rw[←h3] at h1
 by_cases hx:P≤E.exp (-(E.h*lam*T))
 · exact hx
 · have ht:0<P-E.exp (-(E.h*lam*T)):=by grind
   have hpos:=OrderedRing.mul_pos ht (E.pos (lam*T))
   grind
end HomogenizationSigns
#print axioms HomogenizationSigns.finite_hoeffding
#print axioms HomogenizationSigns.sums_count
#print axioms HomogenizationSigns.mgf_bound
#print axioms HomogenizationSigns.finite_sign_tail

