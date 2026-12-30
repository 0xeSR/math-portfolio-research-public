import DictionaryFinite
namespace WilliamsPolynomial
open Lean.Grind SandpileField
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def evalU (x:K):List K→K
 | []=>0
 | c::cs=>c+x*evalU x cs
def addU : List K→List K→List K
 | [],q=>q
 | p,[]=>p
 | a::as',b::bs=> (a+b)::addU as' bs
def scaleU (s:K)(p:List K):List K:=p.map (fun c=>s*c)
def mulU : List K→List K→List K
 | [],_=>[]
 | c::cs,q=>addU (scaleU c q) (0::mulU cs q)
theorem eval_add (x:K)(p q:List K):evalU x (addU p q)=evalU x p+evalU x q:=by
 induction p generalizing q with
 | nil=>rw[addU,evalU];grind
 | cons p ps ih=>
   cases q with
   | nil=>change evalU x (p::ps)=evalU x (p::ps)+0;grind
   | cons q qs=>rw[addU,evalU,evalU,evalU,ih];grind
theorem eval_scale (x s:K)(p:List K):evalU x (scaleU s p)=s*evalU x p:=by
 induction p with
 | nil=>change (0:K)=s*0;grind
 | cons c cs ih=>
   change s*c+x*evalU x (scaleU s cs)=s*(c+x*evalU x cs)
   rw[ih];grind
theorem eval_mul (x:K)(p q:List K):evalU x (mulU p q)=evalU x p*evalU x q:=by
 induction p with
 | nil=>rw[mulU,evalU];grind
 | cons p ps ih=>rw[mulU,eval_add,eval_scale,evalU,ih,evalU];grind
theorem add_length (p q:List K): (addU p q).length≤max p.length q.length:=by
 induction p generalizing q with
 | nil=>rw[addU];omega
 | cons p ps ih=>
   cases q with
   | nil=>change (p::ps).length≤max (p::ps).length 0;omega
   | cons q qs=>rw[addU];simp only[List.length_cons];have h:=ih qs;omega
def factor (a:K):List K→List K
 | []=>[]
 | _::cs=>addU cs (scaleU a (factor a cs))
theorem factor_len (a:K)(p:List K):(factor a p).length≤p.length-1:=by
 induction p with
 | nil=>change 0≤0;omega
 | cons c cs ih=>
   change (addU cs (scaleU a (factor a cs))).length≤cs.length
   have h:=add_length cs (scaleU a (factor a cs))
   unfold scaleU at h
   rw[List.length_map] at h
   exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl _,Nat.le_trans ih (by omega)⟩)
theorem factor_eval (a x:K)(p:List K):
 evalU x p-evalU a p=(x-a)*evalU x (factor a p):=by
 induction p with
 | nil=>rw[evalU,evalU,factor,evalU];grind
 | cons c cs ih=>
   rw[evalU,evalU,factor,eval_add,eval_scale]
   grind
theorem zero_interval (p:List K)(lo hi:K)(hl:lo<hi)
 (hz:∀x:K,lo<x→x<hi→evalU x p=0):∀x:K,evalU x p=0:=by
 have hAll:∀N:Nat,∀p:List K,p.length≤N→∀lo hi:K,lo<hi→
   (∀x:K,lo<x→x<hi→evalU x p=0)→∀x:K,evalU x p=0:=by
   intro N
   induction N with
   | zero=>
     intro p hp lo hi hl hz x
     have h:p=[]:=List.length_eq_zero_iff.mp (by omega)
     rw[h,evalU]
   | succ N ih=>
     intro p hp lo hi hl hz x
     cases p with
     | nil=>rfl
     | cons c cs=>
       let a:K:=(lo+hi)*(2:K)⁻¹
       have hC:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
       have hA:lo<a∧a<hi:=by dsimp[a];grind
       have ha:=hz a hA.1 hA.2
       have hq:∀t:K,lo<t→t<a→evalU t (factor a (c::cs))=0:=by
         intro t ht hta
         have hp:=hz t ht (by grind)
         have he:=factor_eval a t (c::cs)
         rw[hp,ha] at he
         have hn:t-a≠0:=by grind
         grind
       have hLen:=factor_len a (c::cs)
       have hQ:=ih (factor a (c::cs)) (by simp only[List.length_cons] at hp hLen;omega) lo a hA.1 hq x
       have he:=factor_eval a x (c::cs)
       rw[ha,hQ] at he
       grind
 exact hAll p.length p (by omega) lo hi hl hz
inductive Poly (K X:Type) where
| const (c:K)
| var (i:X)
| add (p q:Poly K X)
| mul (p q:Poly K X)
| neg (p:Poly K X)
def eval {X:Type}(x:X→K):Poly K X→K
 | .const c=>c
 | .var i=>x i
 | .add p q=>eval x p+eval x q
 | .mul p q=>eval x p*eval x q
 | .neg p=> -eval x p
def subst {X Y:Type}(a:X→Poly K Y):Poly K X→Poly K Y
 | .const c=>.const c
 | .var i=>a i
 | .add p q=>.add (subst a p) (subst a q)
 | .mul p q=>.mul (subst a p) (subst a q)
 | .neg p=>.neg (subst a p)
theorem eval_subst {X Y:Type}(a:X→Poly K Y)(y:Y→K)(p:Poly K X):
 eval y (subst a p)=eval (fun i=>eval y (a i)) p:=by
 induction p with
 | const c=>rfl
 | var i=>rfl
 | add p q hp hq=>simp only[subst,eval,hp,hq]
 | mul p q hp hq=>simp only[subst,eval,hp,hq]
 | neg p hp=>simp only[subst,eval,hp]
def compile {X:Type}(a:X→List K):Poly K X→List K
 | .const c=>[c]
 | .var i=>a i
 | .add p q=>addU (compile a p) (compile a q)
 | .mul p q=>mulU (compile a p) (compile a q)
 | .neg p=>scaleU (-1) (compile a p)
theorem eval_compile {X:Type}(a:X→List K)(x:K)(p:Poly K X):
 evalU x (compile a p)=eval (fun i=>evalU x (a i)) p:=by
 induction p with
 | const c=>change c+x*0=c;grind
 | var i=>rfl
 | add p q hp hq=>simp only[compile,eval,eval_add,hp,hq]
 | mul p q hp hq=>simp only[compile,eval,eval_mul,hp,hq]
 | neg p hp=>simp only[compile,eval,eval_scale,hp];grind
theorem positive_orthant {d:Nat}(p:Poly K (Fin d))
 (h:∀x:Fin d→K,(∀i,0<x i)→eval x p=0):∀x:Fin d→K,eval x p=0:=by
 intro x
 let M:K:=DictionaryFinite.sumF d (fun i=>mag (x i-1))
 have hM:0≤M:=DictionaryFinite.sumF_nonneg _ (fun i=>mag_nonneg _)
 let a:K:=(1+M)⁻¹
 have ha:0<a:=inv_pos _ (by grind)
 have hC:=Field.mul_inv_cancel (show 1+M≠0 by grind)
 let l:Fin d→List K:=fun i=>[1,x i-1]
 have hLine:∀t:K,0<t→t<a→evalU t (compile l p)=0:=by
   intro t ht hta
   rw[eval_compile]
   apply h
   intro i
   have hI:=DictionaryFinite.sumF_single_le (fun i=>mag (x i-1)) (fun i=>mag_nonneg _) i
   change mag (x i-1)≤M at hI
   have hB: -mag (x i-1)≤x i-1:=by unfold mag;split <;> grind
   have hProd:=OrderedRing.mul_le_mul_of_nonneg_left hI (show 0≤t by grind)
   have hProd2:=OrderedRing.mul_le_mul_of_nonneg_left hB (show 0≤t by grind)
   have hSmall:=OrderedRing.mul_lt_mul_of_pos_right hta (show 0<1+M by grind)
   have hCA:a*(1+M)=1:=by dsimp[a];grind
   rw[hCA] at hSmall
   change 0<1+t*(x i-1+t*0)
   grind
 have hZ:=zero_interval (compile l p) 0 a ha hLine 1
 rw[eval_compile] at hZ
 have he:(fun i=>evalU 1 (l i))=x:=by
   funext i;change 1+1*(x i-1+1*0)=x i;grind
 rwa[he] at hZ
def prodPoly {X:Type}:(m:Nat)→(Fin m→Poly K X)→Poly K X
 | 0,_=>.const 1
 | m+1,P=>.mul (prodPoly m (fun i=>P i.castSucc)) (P (Fin.last m))
theorem prod_zero {X:Type}{m:Nat}(P:Fin m→Poly K X)(x:X→K)(j:Fin m)(h:eval x (P j)=0):
 eval x (prodPoly m P)=0:=by
 induction m with
 | zero=>exact Fin.elim0 j
 | succ m ih=>
   rw[prodPoly,eval]
   refine Fin.lastCases (motive:=fun j=>eval x (P j)=0→eval x (prodPoly m (fun i=>P i.castSucc))*eval x (P (Fin.last m))=0) ?_ ?_ j h
   · intro h;rw[h];grind
   · intro j h
     rw[ih (fun i=>P i.castSucc) j h]
     grind
theorem prod_nonzero {X:Type}{m:Nat}(P:Fin m→Poly K X)(x:X→K)(h:∀j,eval x (P j)≠0):
 eval x (prodPoly m P)≠0:=by
 induction m with
 | zero=>change (1:K)≠0;grind
 | succ m ih=>
   rw[prodPoly,eval]
   have h1:=ih (fun i=>P i.castSucc) (fun i=>h i.castSucc)
   have h2:=h (Fin.last m)
   grind
def sumPoly {X:Type}:(m:Nat)→(Fin m→Poly K X)→Poly K X
 | 0,_=>.const 0
 | m+1,P=>.add (sumPoly m (fun i=>P i.castSucc)) (P (Fin.last m))
theorem eval_sumPoly {X:Type}{m:Nat}(P:Fin m→Poly K X)(x:X→K):
 eval x (sumPoly m P)=DictionaryFinite.sumF m (fun i=>eval x (P i)):=by
 induction m with
 | zero=>rfl
 | succ m ih=>rw[sumPoly,eval,DictionaryFinite.sumF_succ,ih]
#print axioms eval_add
#print axioms eval_scale
#print axioms eval_mul
#print axioms add_length
#print axioms factor_len
#print axioms factor_eval
#print axioms zero_interval
#print axioms eval_subst
#print axioms eval_compile
#print axioms positive_orthant
#print axioms prod_zero
#print axioms prod_nonzero
#print axioms eval_sumPoly
end WilliamsPolynomial

