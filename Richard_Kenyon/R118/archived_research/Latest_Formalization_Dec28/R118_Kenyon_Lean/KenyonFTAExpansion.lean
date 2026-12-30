import KenyonFTAMinimum
namespace KenyonFTAExpansion
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonPolynomialBridge KenyonComplexCompact KenyonFTADirection
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {F:Type} [Field F]
def evalList (x:F):List F→F
 |[]=>0
 |a::rs=>a+x*evalList x rs
def lastCoeff : List F→F
 |[]=>0
 |[a]=>a
 |_::b::rs=>lastCoeff (b::rs)
def blend (z a:F):List F→List F
 |[]=>[a]
 |b::rs=>(a+z*b)::blend z b rs
def mulLinear (z:F):List F→List F
 |[]=>[]
 |a::rs=>(z*a)::blend z a rs
def addConst (a:F):List F→List F
 |[]=>[a]
 |b::rs=>(a+b)::rs
theorem eval_blend (z a x:F)(rs:List F):evalList x (blend z a rs)=a+(z+x)*evalList x rs:=by
 induction rs generalizing a with
 |nil=>simp[evalList,blend];grind
 |cons b rs ih=>simp only[blend,evalList,ih];grind
theorem eval_mulLinear (z x:F)(rs:List F):evalList x (mulLinear z rs)=(z+x)*evalList x rs:=by
 cases rs with
 |nil=>simp[evalList,mulLinear];grind
 |cons a rs=>simp only[mulLinear,evalList,eval_blend];grind
theorem eval_addConst (a x:F)(rs:List F):evalList x (addConst a rs)=a+evalList x rs:=by
 cases rs <;> simp[addConst,evalList] <;> grind
theorem blend_length (z a:F)(rs:List F):(blend z a rs).length=rs.length+1:=by
 induction rs generalizing a with
 |nil=>rfl
 |cons b rs ih=>simp only[blend,List.length_cons,ih]
theorem mulLinear_length (z:F)(rs:List F)(h:rs≠[]):(mulLinear z rs).length=rs.length+1:=by
 cases rs with
 |nil=>contradiction
 |cons a rs=>simp only[mulLinear,List.length_cons,blend_length]
theorem addConst_length (a:F)(rs:List F)(h:rs≠[]):(addConst a rs).length=rs.length:=by
 cases rs with
 |nil=>contradiction
 |cons b rs=>rfl
theorem last_cons_tail (a:F)(rs:List F)(h:rs≠[]):lastCoeff (a::rs)=lastCoeff rs:=by
 cases rs with
 |nil=>contradiction
 |cons b rs=>rfl
theorem blend_nonempty (z a:F)(rs:List F):blend z a rs≠[]:=by
 intro he
 have h:=blend_length z a rs
 rw[he] at h
 simp at h
theorem blend_last (z a:F)(rs:List F):lastCoeff (blend z a rs)=lastCoeff (a::rs):=by
 induction rs generalizing a with
 |nil=>rfl
 |cons b rs ih=>
   rw[blend,last_cons_tail _ _ (blend_nonempty z b rs),ih]
   rfl
theorem mulLinear_last (z:F)(rs:List F)(h:rs≠[]):lastCoeff (mulLinear z rs)=lastCoeff rs:=by
 cases rs with
 |nil=>contradiction
 |cons a rs=>
   rw[mulLinear,last_cons_tail _ _ (blend_nonempty z a rs),blend_last]
theorem addConst_last (a:F)(rs:List F)(h:2≤rs.length):lastCoeff (addConst a rs)=lastCoeff rs:=by
 cases rs with
 |nil=>simp at h
 |cons b rs=>
   cases rs with
   |nil=>simp at h
   |cons c rs=>rfl
def translate (z:F):(n:Nat)→V (K:=F) (n+1)→List F
 |0,p=>[p 0]
 |n+1,p=>addConst (p 0) (mulLinear z (translate z n (fun i=>p i.succ)))
theorem translate_length (z:F)(n:Nat)(p:V (K:=F) (n+1)):(translate z n p).length=n+1:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   rw[translate]
   have hL:=ih (fun i=>p i.succ)
   have hN:translate z n (fun i=>p i.succ)≠[]:=by intro he;rw[he] at hL;simp at hL
   have hM:=mulLinear_length z _ hN
   have hP:mulLinear z (translate z n (fun i=>p i.succ))≠[]:=by intro he;rw[he] at hM;simp at hM
   rw[addConst_length _ _ hP,hM,hL]
theorem translate_last (z:F)(n:Nat)(p:V (K:=F) (n+1)):
 lastCoeff (translate z n p)=p (Fin.last n):=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   rw[translate]
   have hL:=translate_length z n (fun i=>p i.succ)
   have hN:translate z n (fun i=>p i.succ)≠[]:=by intro he;rw[he] at hL;simp at hL
   have hM:=mulLinear_length z _ hN
   rw[addConst_last _ _ (by omega),mulLinear_last _ _ hN,ih]
   rfl
theorem translate_eval (z x:F)(n:Nat)(p:V (K:=F) (n+1)):
 evalList x (translate z n p)=evalP n p (z+x):=by
 induction n with
 |zero=>change p 0+x*0=p 0;grind
 |succ n ih=>
   rw[translate,eval_addConst,eval_mulLinear,ih]
   rfl
theorem first_nonzero (rs:List F)(h:lastCoeff rs≠0):
 ∃k:Nat,∃a:F,∃tail:List F,a≠0∧∀x:F,evalList x rs=x^k*(a+x*evalList x tail):=by
 induction rs with
 |nil=>exact False.elim (h rfl)
 |cons a rs ih=>
   by_cases ha:a=0
   · have hN:rs≠[]:=by intro he;rw[he,ha] at h;exact h rfl
     have hL:lastCoeff rs≠0:=by rw[←last_cons_tail a rs hN];exact h
     obtain ⟨k,b,tail,hb,H⟩:=ih hL
     refine ⟨k+1,b,tail,hb,?_⟩
     intro x
     rw[evalList,ha,H x,Semiring.pow_succ]
     grind
   · refine ⟨0,a,rs,ha,?_⟩
     intro x
     rw[evalList,Semiring.pow_zero]
     grind
theorem translated_first_nonzero (n:Nat)(hn:0<n)(p:V (K:=F) (n+1))(hLead:p (Fin.last n)≠0)(z:F):
 ∃k:Nat,0<k∧∃a:F,∃tail:List F,a≠0∧∀x:F,
 evalP n p (z+x)=evalP n p z+x^k*(a+x*evalList x tail):=by
 let rs:=translate z n p
 have hL:=translate_length z n p
 change rs.length=n+1 at hL
 have hLast:=translate_last z n p
 change lastCoeff rs=p (Fin.last n) at hLast
 have hEval:∀x:F,evalList x rs=evalP n p (z+x):=fun x=>translate_eval z x n p
 cases hR:rs with
 |nil=>rw[hR] at hL;simp at hL
 |cons b tail=>
   have hN:tail≠[]:=by intro he;rw[hR,he] at hL;simp at hL;omega
   have hL':lastCoeff tail≠0:=by
     rw[hR,last_cons_tail b tail hN] at hLast
     rw[hLast]
     exact hLead
   have hb:evalP n p z=b:=by
     have hh:=hEval 0
     rw[hR,evalList] at hh
     have he:z+0=z:=by grind
     rw[he] at hh
     grind
   obtain ⟨k,a,r,ha,H⟩:=first_nonzero tail hL'
   refine ⟨k+1,by omega,a,r,ha,?_⟩
   intro x
   rw[←hEval x,hR,evalList,H x,hb,Semiring.pow_succ]
   grind
end KenyonFTAExpansion
#print axioms KenyonFTAExpansion.translate_eval
#print axioms KenyonFTAExpansion.translated_first_nonzero

