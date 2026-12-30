import R04ComplexBessel
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04FiniteRecovery
open Lean.Grind R04PauliOperator R04Finite R04FiniteBessel R04ComplexBessel
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
local instance : NatCast F := Semiring.natCast
theorem cast_pos (n:Nat)(h:0<n):(0:F)<(n:F):=by
 cases n with
 |zero=>omega
 |succ n=>
   rw[Semiring.natCast_succ]
   have h0:(0:F)≤(n:F):=OrderedRing.natCast_nonneg
   grind
theorem inverse_nonneg (a:F)(ha:0<a):0≤a⁻¹:=by
 by_cases h:0≤a⁻¹
 · exact h
 · have hh:a⁻¹<0:=by grind
   have hneg:=OrderedRing.mul_neg_of_pos_of_neg ha hh
   have he:a*a⁻¹=1:=by grind
   grind
def absSq (z:F×F):F:=z.1*z.1+z.2*z.2
def pulledTarget {A B:Type}(K:A→B→F×F)(ab:A×B):F×F:=
 ((K ab.1 ab.2).1,-(K ab.1 ab.2).2)
def krausAmplitudeRe {A B:Type}(L:List A)(M:List B)(K:A→B→F×F)(v:A×B→F×F):F:=
 sumOn (cross L M) (fun ab=>(K ab.1 ab.2).1*(v ab).1-(K ab.1 ab.2).2*(v ab).2)
def krausAmplitudeIm {A B:Type}(L:List A)(M:List B)(K:A→B→F×F)(v:A×B→F×F):F:=
 sumOn (cross L M) (fun ab=>(K ab.1 ab.2).1*(v ab).2+(K ab.1 ab.2).2*(v ab).1)
theorem amplitude_re {A B:Type}(L:List A)(M:List B)(K:A→B→F×F)(v:A×B→F×F):
 krausAmplitudeRe L M K v=realInner (cross L M) v (pulledTarget K):=by
 unfold krausAmplitudeRe realInner pulledTarget
 apply sumOn_congr
 intro ab _
 grind
theorem amplitude_im {A B:Type}(L:List A)(M:List B)(K:A→B→F×F)(v:A×B→F×F):
 krausAmplitudeIm L M K v= -imagInner (cross L M) v (pulledTarget K):=by
 unfold krausAmplitudeIm imagInner pulledTarget
 rw[←sumOn_neg]
 apply sumOn_congr
 intro ab _
 grind
theorem pulled_target_norm {A B:Type}(L:List A)(M:List B)(K:A→B→F×F):
 realInner (cross L M) (pulledTarget K) (pulledTarget K)=
 sumOn L (fun a=>sumOn M (fun b=>absSq (K a b))):=by
 unfold realInner
 rw[sum_cross]
 apply sumOn_congr
 intro a _
 apply sumOn_congr
 intro b _
 unfold pulledTarget absSq
 grind
def tracePreservingDiagonal {A B J:Type}(L:List A)(M:List B)(Js:List J)(K:J→A→B→F×F):Prop:=
 ∀b∈M,sumOn Js (fun j=>sumOn L (fun a=>absSq (K j a b)))=1
theorem tp_pulled_norm_sum {A B J:Type}(L:List A)(M:List B)(Js:List J)(K:J→A→B→F×F)
 (hTP:tracePreservingDiagonal L M Js K):
 sumOn Js (fun j=>realInner (cross L M) (pulledTarget (K j)) (pulledTarget (K j)))=(M.length:F):=by
 have he:(fun j=>realInner (cross L M) (pulledTarget (K j)) (pulledTarget (K j)))=
  (fun j=>sumOn L (fun a=>sumOn M (fun b=>absSq (K j a b)))):=by funext j;exact pulled_target_norm L M (K j)
 rw[he,sumOn_swap]
 have he2:(fun a=>sumOn Js (fun j=>sumOn M (fun b=>absSq (K j a b))))=
  (fun a=>sumOn M (fun b=>sumOn Js (fun j=>absSq (K j a b)))):=by
   funext a
   rw[sumOn_swap]
 rw[he2,sumOn_swap]
 have he3:sumOn M (fun b=>sumOn L (fun a=>sumOn Js (fun j=>absSq (K j a b))))=
  sumOn M (fun _=>(1:F)):=by
   apply sumOn_congr
   intro b hb
   rw[sumOn_swap]
   exact hTP b hb
 rw[he3,sumOn_const]
 grind
def recoveryFidelity {A B I J:Type}(L:List A)(M:List B)(Ixs:List I)(Js:List J)
 (v:I→A×B→F×F)(K:J→A→B→F×F):F:=
 (sumOn Js (fun j=>sumOn Ixs (fun i=>absSq (krausAmplitudeRe L M (K j) (v i),krausAmplitudeIm L M (K j) (v i)))))/
 ((L.length:F)*(Ixs.length:F))
theorem finite_kraus_bell_bound {A B I J:Type}[DecidableEq I]
 (L:List A)(M:List B)(Ixs:List I)(Js:List J)(v:I→A×B→F×F)(K:J→A→B→F×F)
 (hD:L.length=M.length)(hL:0<L.length)(hI:0<Ixs.length)(hN:Ixs.Nodup)
 (hV:ComplexOrthonormal (cross L M) Ixs v)(hTP:tracePreservingDiagonal L M Js K):
 recoveryFidelity L M Ixs Js v K≤1/(Ixs.length:F):=by
 have h:=sum_le Js
  (fun j=>sumOn Ixs (fun i=>absSq (krausAmplitudeRe L M (K j) (v i),krausAmplitudeIm L M (K j) (v i))))
  (fun j=>realInner (cross L M) (pulledTarget (K j)) (pulledTarget (K j))) (by
    intro j _
    have hb:=complex_bessel (cross L M) Ixs hN v hV (pulledTarget (K j))
    have he:(fun i=>absSq (krausAmplitudeRe L M (K j) (v i),krausAmplitudeIm L M (K j) (v i)))=
     (fun i=>realInner (cross L M) (v i) (pulledTarget (K j))*realInner (cross L M) (v i) (pulledTarget (K j))+
       imagInner (cross L M) (v i) (pulledTarget (K j))*imagInner (cross L M) (v i) (pulledTarget (K j))) :=by
       funext i
       unfold absSq
       rw[amplitude_re,amplitude_im]
       grind
    rw[he]
    exact hb)
 rw[tp_pulled_norm_sum L M Js K hTP,←hD] at h
 unfold recoveryFidelity
 have hd:(0:F)<(L.length:F):=cast_pos _ hL
 have hi:(0:F)<(Ixs.length:F):=cast_pos _ hI
 have hprod:(0:F)<(L.length:F)*(Ixs.length:F):=OrderedRing.mul_pos hd hi
 have hinv:(0:F)≤((L.length:F)*(Ixs.length:F))⁻¹:=inverse_nonneg _ hprod
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right h hinv
 have he:(L.length:F)*((L.length:F)*(Ixs.length:F))⁻¹=1/(Ixs.length:F):=by grind
 rw[he] at hmul
 rw[Field.div_eq_mul_inv]
 exact hmul
#print axioms cast_pos
#print axioms inverse_nonneg
#print axioms amplitude_re
#print axioms amplitude_im
#print axioms pulled_target_norm
#print axioms tp_pulled_norm_sum
#print axioms finite_kraus_bell_bound
end R04FiniteRecovery
