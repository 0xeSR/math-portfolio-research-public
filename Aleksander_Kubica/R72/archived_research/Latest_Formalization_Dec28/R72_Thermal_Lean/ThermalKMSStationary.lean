import ThermalKMSFull
namespace ThermalKMSStationary
open ThermalKMS ThermalKMSFull Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem add_zero (z:C K):add z zero=z:=by apply C_ext <;> unfold add zero <;> grind
theorem zero_add (z:C K):add zero z=z:=by apply C_ext <;> unfold add zero <;> grind
theorem add_comm (z w:C K):add z w=add w z:=by apply C_ext <;> unfold add <;> grind
theorem add_assoc (z w u:C K):add (add z w) u=add z (add w u):=by apply C_ext <;> unfold add <;> grind
theorem sum_add_map {X:Type}(xs:List X)(f g:X→C K):
 csum (xs.map (fun x=>add (f x) (g x)))=add (csum (xs.map f)) (csum (xs.map g)):=by
 induction xs with
 |nil=>exact (add_zero zero).symm
 |cons x xs ih=>
   simp only[List.map_cons,csum,ih]
   apply C_ext <;> unfold add <;> grind
theorem sum_comm {X Y:Type}(xs:List X)(ys:List Y)(f:X→Y→C K):
 csum (xs.map (fun x=>csum (ys.map (f x))))=
 csum (ys.map (fun y=>csum (xs.map (fun x=>f x y)))):=by
 induction xs with
 |nil=>
   change zero=csum (ys.map (fun _=>zero))
   induction ys with
   |nil=>rfl
   |cons y ys ih=>simp only[List.map_cons,csum,zero_add];exact ih
 |cons x xs ih=>
   simp only[List.map_cons,csum]
   rw[ih,←sum_add_map]
theorem sum_single_zero {I:Type}[DecidableEq I](xs:List I)(j:I)(z:I→C K)(h:j∉xs):
 csum (xs.map (fun i=>if i=j then z i else zero))=zero:=by
 induction xs with
 |nil=>rfl
 |cons i xs ih=>
   have hi:i≠j:=fun he=>h (he ▸ List.mem_cons_self)
   have hx:j∉xs:=fun he=>h (List.mem_cons_of_mem _ he)
   simp only[List.map_cons,csum,if_neg hi,ih hx,zero_add]
theorem sum_single {I:Type}[DecidableEq I](xs:List I)(j:I)(z:I→C K)(hn:xs.Nodup)(h:j∈xs):
 csum (xs.map (fun i=>if i=j then z i else zero))=z j:=by
 induction xs with
 |nil=>simp at h
 |cons i xs ih=>
   have hN:=List.nodup_cons.mp hn
   rw[List.mem_cons] at h
   rcases h with he|he
   · subst i
     simp only[List.map_cons,csum,sum_single_zero xs j z hN.1,add_zero];simp
   · have hi:i≠j:=fun he'=>hN.1 (he' ▸ he)
     simp only[List.map_cons,csum,if_neg hi,zero_add,ih hN.2 he]
theorem sum_diag_gain {I:Type}(xs:List I)(Js:List (I→I→C K))(i j:I):
 csum (xs.map (fun a=>totalGain Js i j a a))=totalRate xs Js i j:=by
 unfold totalGain totalRate rate gainCoeff
 exact sum_comm xs Js (fun a J=>mul (conj (J a i)) (J a j))
theorem sum_diag_left {I:Type}[DecidableEq I](xs:List I)(hn:xs.Nodup)(p:I→K)(R:I→I→C K)(i j:I)(hj:j∈xs):
 csum (xs.map (fun a=>leftCoeff p R i j a a))=conj (drift p R j i):=by
 exact sum_single xs j (fun a=>conj (drift p R a i)) hn hj
theorem sum_diag_right {I:Type}[DecidableEq I](xs:List I)(hn:xs.Nodup)(p:I→K)(R:I→I→C K)(i j:I)(hi:i∈xs):
 csum (xs.map (fun a=>rightCoeff p R i j a a))=drift p R i j:=by
 exact sum_single xs i (fun a=>drift p R a j) hn hi
theorem drift_sum {I:Type}(p:I→K)(hp:∀i,0<p i)(R:I→I→C K)(hR:∀i j,R i j=conj (R j i))(i j:I):
 add (conj (drift p R j i)) (drift p R i j)=R i j:=by
 rw[drift_formula p hp R j i,drift_formula p hp R i j,conj_scale,←hR i j]
 have hi:=hp i
 have hj:=hp j
 have h1:p i+p j≠0:=by grind
 have h2:p j+p i≠0:=by grind
 have h:(p j/(p j+p i):K)+p i/(p i+p j)=1:=by grind
 apply C_ext <;> unfold add scale <;> grind
theorem generator_unital {I:Type}[DecidableEq I](xs:List I)(hn:xs.Nodup)(hc:∀i:I,i∈xs)
 (p:I→K)(hp:∀i,0<p i)(Js:List (I→I→C K))(i j:I):
 csum (xs.map (fun a=>genCoeff xs p Js i j a a))=zero:=by
 unfold genCoeff
 rw[sum_add_map,sum_diag_gain]
 have he:xs.map (fun a=>scale (-1) (add (leftCoeff p (totalRate xs Js) i j a a) (rightCoeff p (totalRate xs Js) i j a a)))=
      (xs.map (fun a=>add (leftCoeff p (totalRate xs Js) i j a a) (rightCoeff p (totalRate xs Js) i j a a))).map (scale (-1)):=by rw[List.map_map];rfl
 rw[he,←scale_sum,sum_add_map,sum_diag_left xs hn p _ i j (hc j),sum_diag_right xs hn p _ i j (hc i)]
 rw[drift_sum p hp _ (totalRate_hermitian xs Js) i j]
 apply C_ext <;> unfold add scale zero <;> grind
theorem generator_stationary_gibbs {I:Type}[DecidableEq I](xs:List I)(hn:xs.Nodup)(hc:∀i:I,i∈xs)
 (p:I→K)(hp:∀i,0<p i)(Js:List (I→I→C K))(hJ:∀J,J∈Js→modularJump p J)(a b:I):
 csum (xs.map (fun i=>scale (p i*p i) (genCoeff xs p Js i i a b)))=zero:=by
 have he:xs.map (fun i=>scale (p i*p i) (genCoeff xs p Js i i a b))=
    xs.map (fun i=>scale (p a*p b) (conj (genCoeff xs p Js a b i i))):=by
   apply List.map_congr_left
   intro i _
   exact generator_kms_coeff xs p hp Js hJ i i a b
 rw[he]
 have hmap:xs.map (fun i=>scale (p a*p b) (conj (genCoeff xs p Js a b i i)))=
      ((xs.map (fun i=>genCoeff xs p Js a b i i)).map conj).map (scale (p a*p b)):=by simp only[List.map_map];rfl
 rw[hmap,←scale_sum,←conj_sum,generator_unital xs hn hc p hp Js a b,conj_zero]
 apply C_ext <;> unfold scale zero <;> grind
end ThermalKMSStationary
#print axioms ThermalKMSStationary.generator_unital
#print axioms ThermalKMSStationary.generator_stationary_gibbs

