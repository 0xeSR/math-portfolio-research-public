import Vu95Multiplicity
namespace Vu95Nilpotent
open Vu95Generic Vu95Triangular Vu95CharDet VuDetSimilarity VuDetMultiply VuDetRank VuDetRows VuDetUnique Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
def iterateAct {X:Type}(cols:List X)(M:X→X→K):Nat→(X→K)→(X→K)
 |0,v=>v
 |k+1,v=>act cols M (iterateAct cols M k v)
theorem sum_all_zero {X:Type}(xs:List X)(f:X→K)(h:∀x,x∈xs→f x=0):
 (xs.map f).sum=0:=by
 induction xs with
 |nil=>rfl
 |cons x xs ih=>
   rw[List.map_cons,List.sum_cons,h x List.mem_cons_self,ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
   grind
theorem strictUpper_iterate_zero {X:Type}(rank:X→Nat)(n:Nat)(hb:∀i,rank i<n)(cols:List X)(M:X→X→K)
 (hU:∀i j,rank j≤rank i→M i j=0)(v:X→K)(k:Nat)(i:X)(hk:n≤rank i+k):
 iterateAct cols M k v i=0:=by
 induction k generalizing i with
 |zero=>have h:=hb i;omega
 |succ k ih=>
   unfold iterateAct act
   apply sum_all_zero
   intro j _
   by_cases h:rank j≤rank i
   · rw[hU i j h]
     grind
   · have hn:n≤rank j+k:=by omega
     rw[ih j hn]
     grind
theorem strictUpper_nilpotent {X:Type}(rank:X→Nat)(n:Nat)(hb:∀i,rank i<n)(cols:List X)(M:X→X→K)
 (hU:∀i j,rank j≤rank i→M i j=0)(v:X→K):
 iterateAct cols M n v=(fun _=>0):=by
 funext i
 exact strictUpper_iterate_zero rank n hb cols M hU v n i (by omega)
theorem intertwine_iterate {X:Type}(cols:List X)(M T:X→X→K)(P:(X→K)→(X→K))
 (h:∀v,act cols M (P v)=P (act cols T v))(k:Nat)(v:X→K):
 iterateAct cols M k (P v)=P (iterateAct cols T k v):=by
 induction k with
 |zero=>rfl
 |succ k ih=>rw[iterateAct,iterateAct,ih,h]
def matPower {X:Type}[DecidableEq X](cols:List X)(M:X→X→K):Nat→X→X→K
 |0=>identity
 |k+1=>matMul cols M (matPower cols M k)
theorem matPower_act {X:Type}[DecidableEq X](cols:List X)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)(M:X→X→K)(k:Nat)(v:X→K):
 act cols (matPower cols M k) v=iterateAct cols M k v:=by
 induction k with
 |zero=>exact identity_act cols hc hAll v
 |succ k ih=>rw[matPower,act_mul,ih,iterateAct]
theorem zeroMat_act {X:Type}(cols:List X)(v:X→K):
 act cols (fun _ _=>0) v=(fun _=>0):=by
 funext i
 unfold act
 apply sum_all_zero
 intro j _
 grind
theorem nilpotent_similarity {X:Type}[DecidableEq X](rank:X→Nat)(n:Nat)(hb:∀i,rank i<n)(cols:List X)
 (hc:cols.Nodup)(hAll:∀i:X,i∈cols)(M T:X→X→K)(P Q:(X→K)→(X→K))
 (hInv:∀v,P (Q v)=v)(hP0:P (fun _=>0)=(fun _=>0))
 (hConj:∀v,act cols M (P v)=P (act cols T v))(hU:∀i j,rank j≤rank i→T i j=0):
 matPower cols M n=(fun _ _=>0):=by
 apply act_ext cols _ _ hc hAll
 intro v
 rw[matPower_act cols hc hAll,zeroMat_act]
 have h:=intertwine_iterate cols M T P hConj n (Q v)
 rw[hInv,strictUpper_nilpotent rank n hb cols T hU,hP0] at h
 exact h
theorem sign_opposite (b:Bool):sign (K:=K) b+sign (!b)=0:=by cases b <;> simp[sign] <;> grind
theorem even_tri_strict {m:Nat}(a b:Mask m)(hDiag:∀i,b i i= !(a i i)):
 ∀i j,rankEven j≤rankEven i→triEven (K:=K) a b i j=0:=by
 intro i j h
 by_cases hL:rankEven j<rankEven i
 · exact triEven_upper a b i j hL
 · have he:rankEven i=rankEven j:=by omega
   have hh:=rankEven_inj i j he
   subst j
   cases i with
   |inl i=>rw[triEven_diag_first,hDiag i,sign_opposite]
   |inr i=>exact triEven_diag_second a b i
theorem even_nilpotent {m:Nat}(a b:Mask m)(hDiag:∀i,b i i= !(a i i)):
 matPower (colsEven m) (evenMat (K:=K) a b) (m+m)=(fun _ _=>0):=by
 apply nilpotent_similarity rankEven (m+m) rankEven_bound (colsEven m)
   (rankCols_nodup rankEven (m+m) rankEven_surj)
   (rankCols_complete rankEven (m+m) rankEven_surj rankEven_inj rankEven_bound)
   (evenMat a b) (triEven a b) PEven QEven
 · exact fun v=>(PEven_inv v).1
 · funext i
   cases i <;> simp[PEven] <;> grind
 · intro v
   rw[actEven_eq,actEven_eq]
   exact conjEven a b v
 · exact even_tri_strict a b hDiag
end Vu95Nilpotent
#print axioms Vu95Nilpotent.nilpotent_similarity
#print axioms Vu95Nilpotent.even_nilpotent

