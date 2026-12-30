import InradiusProjection
import InradiusRestricted
namespace InradiusVectorWalk
noncomputable section
local instance (d:Nat) : DecidableEq (Fin d→Int) := fun a b=>Classical.propDecidable (a=b)
open Lean.Grind SandpileField SandpileGrid SandpileWalk DictionaryFinite InradiusDirection InradiusRestricted InradiusAxisExpect InradiusOneAxis InradiusProjection
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def unit {d:Nat}(i:Fin d):Fin d→Int:=fun j=>if j=i then 1 else 0
def plus {d:Nat}(i:Fin d)(q:Fin d→Int):Fin d→Int:=fun j=>q j+unit i j
def minus {d:Nat}(i:Fin d)(q:Fin d→Int):Fin d→Int:=fun j=>q j-unit i j
def signExpect {d:Nat}:List (Fin d)→((Fin d→Int)→K)→(Fin d→Int)→K
 |[],f,q=>f q
 |i::is,f,q=>(signExpect is f (plus i q)+signExpect is f (minus i q))*(2:K)⁻¹
theorem sign_add {d:Nat}(xs:List (Fin d))(f g:(Fin d→Int)→K)(q:Fin d→Int):
 signExpect xs (fun v=>f v+g v) q=signExpect xs f q+signExpect xs g q:=by
 induction xs generalizing q with
 | nil=>rfl
 | cons i is ih=>rw[signExpect,signExpect,signExpect,ih,ih];grind
theorem sign_le {d:Nat}(xs:List (Fin d))(f g:(Fin d→Int)→K)(h:∀q,f q≤g q)(q:Fin d→Int):
 signExpect xs f q≤signExpect xs g q:=by
 induction xs generalizing q with
 | nil=>exact h q
 | cons i is ih=>
   rw[signExpect,signExpect]
   have h1:=ih (plus i q)
   have h2:=ih (minus i q)
   have hI:=inv_pos (2:K) (by grind)
   exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) (by grind)
theorem sign_zero {d:Nat}(xs:List (Fin d))(q:Fin d→Int):signExpect xs (fun _=>(0:K)) q=0:=by
 induction xs generalizing q with
 | nil=>rfl
 | cons i is ih=>rw[signExpect,ih,ih];grind
theorem dot_unit {d:Nat}(p:Fin d→K)(i:Fin d):intDot p (unit i)=p i:=by
 unfold intDot
 have he:(fun j=>p j*z (unit i j))=(fun j=>if j=i then p j else 0):=by
   funext j
   unfold unit
   split
   next h=>rw[z_one];grind
   next h=>rw[z_zero];grind
 rw[he,sumF_single]
theorem dot_plus {d:Nat}(p:Fin d→K)(i:Fin d)(q:Fin d→Int):intDot p (plus i q)=intDot p q+p i:=by
 unfold intDot plus
 have he:(fun j=>p j*z (q j+unit i j))=(fun j=>p j*z (q j)+p j*z (unit i j)):=by
   funext j;rw[z_add];grind
 rw[he,sumF_add]
 have h:=dot_unit p i
 unfold intDot at h
 rw[h]
theorem dot_minus {d:Nat}(p:Fin d→K)(i:Fin d)(q:Fin d→Int):intDot p (minus i q)=intDot p q-p i:=by
 unfold intDot minus
 have he:(fun j=>p j*z (q j-unit i j))=(fun j=>p j*z (q j)-p j*z (unit i j)):=by
   funext j;rw[z_sub];grind
 rw[he,sumF_sub]
 have h:=dot_unit p i
 unfold intDot at h
 rw[h]
theorem dot_zero {d:Nat}(p:Fin d→K):intDot p (fun _=>0)=0:=by
 unfold intDot
 have he:(fun j=>p j*z (0:Int))=(fun _=>(0:K)):=by funext j;rw[z_zero];grind
 rw[he,sumF_zeroFun]
theorem sign_projection {d:Nat}(p:Fin d→K)(xs:List (Fin d))(q:Fin d→Int)(x:K):
 signExpect xs (fun v=>delta (x-intDot p v)) q=walk p xs delta (x-intDot p q):=by
 induction xs generalizing q with
 | nil=>rfl
 | cons i is ih=>
   rw[signExpect,ih,ih,walk,Step,dot_plus,dot_minus]
   have e1:x-(intDot p q+p i)=x-intDot p q-p i:=by grind
   have e2:x-(intDot p q-p i)=x-intDot p q+p i:=by grind
   rw[e1,e2]
noncomputable def indicator {d:Nat}(q v:Fin d→Int):K:=by classical exact if v=q then 1 else 0
noncomputable def vectorMass {d:Nat}(N:Nat)(q:Fin d→Int):K:=expect d N (fun xs=>signExpect xs (indicator q) (fun _=>0))
theorem vector_nonneg {d:Nat}(hd:0<d)(N:Nat)(q:Fin d→Int):0≤vectorMass (K:=K) N q:=by
 apply expect_nonneg d hd N
 intro xs
 have h:=sign_le xs (fun _=>(0:K)) (indicator q) (by intro v;unfold indicator;split <;> grind) (fun _=>0)
 rwa[sign_zero] at h
theorem sumL_addMap {A:Type}(L:List A)(f g:A→K):
 sumL (L.map (fun a=>f a+g a))=sumL (L.map f)+sumL (L.map g):=by
 induction L with
 | nil=>change (0:K)=0+0;grind
 | cons a as' ih=>
   change f a+g a+sumL (as'.map (fun a=>f a+g a))=f a+sumL (as'.map f)+(g a+sumL (as'.map g))
   rw[ih];grind
theorem sign_list {d:Nat}(xs:List (Fin d))(L:List (Fin d→Int))(q:Fin d→Int):
 signExpect xs (fun v=>sumL (L.map (fun a=>indicator (K:=K) a v))) q=
 sumL (L.map (fun a=>signExpect xs (indicator (K:=K) a) q)):=by
 induction L with
 | nil=>exact sign_zero xs q
 | cons a as' ih=>
   change signExpect xs (fun v=>indicator (K:=K) a v+sumL (as'.map (fun b=>indicator b v))) q=_
   rw[sign_add,ih]
   rfl
theorem expect_list {A:Type}(d N:Nat)(hd:0<d)(L:List A)(f:A→List (Fin d)→K):
 expect d N (fun xs=>sumL (L.map (fun a=>f a xs)))=sumL (L.map (fun a=>expect d N (f a))):=by
 induction L with
 | nil=>exact expect_const d hd N 0
 | cons a as' ih=>
   change expect d N (fun xs=>f a xs+sumL (as'.map (fun b=>f b xs)))=_
   rw[expect_add,ih]
   rfl
theorem indicator_sum {d:Nat}(L:List (Fin d→Int))(hn:L.Nodup)(v:Fin d→Int):
 sumL (L.map (fun a=>indicator (K:=K) a v))=(if v∈L then (1:K) else 0):=by
 classical
 induction L with
 | nil=>simp[sumL]
 | cons a as' ih=>
   obtain ⟨ha,ht⟩:=List.nodup_cons.mp hn
   change indicator (K:=K) a v+sumL (as'.map (fun b=>indicator b v))=_
   rw[ih ht]
   unfold indicator
   by_cases he:v=a
   · subst v
     rw[if_pos rfl,if_neg ha,if_pos (List.mem_cons_self)]
     grind
   · rw[if_neg he]
     have hm:v∈a::as'↔v∈as':=by simp[he]
     by_cases ht':v∈as'
     · rw[if_pos ht',if_pos (hm.mpr ht')];grind
     · rw[if_neg ht',if_neg (fun h=>ht' (hm.mp h))];grind
theorem finite_projection {d:Nat}(hd:0<d)(p:Fin d→K)(N:Nat)(x:K)(L:List (Fin d→Int))(hn:L.Nodup)
 (hL:∀q∈L,intDot p q=x):
 sumL (L.map (vectorMass (K:=K) N))≤projectionMass p N x:=by
 classical
 unfold vectorMass projectionMass
 rw[←expect_list d N hd]
 apply expect_le d hd N
 intro xs
 rw[←sign_list]
 have h:=sign_le xs (fun v=>sumL (L.map (fun a=>indicator (K:=K) a v))) (fun v=>delta (x-intDot p v)) (by
   intro v
   rw[indicator_sum L hn]
   unfold delta
   by_cases hv:v∈L
   · rw[if_pos hv,hL v hv]
     have he:x-x=0:=by grind
     rw[he,if_pos rfl];grind
   · rw[if_neg hv]
     split <;> grind) (fun _=>0)
 rw[sign_projection,dot_zero] at h
 have he:x-0=x:=by grind
 rwa[he] at h
#print axioms sign_add
#print axioms sign_le
#print axioms sign_zero
#print axioms dot_unit
#print axioms dot_plus
#print axioms dot_minus
#print axioms dot_zero
#print axioms sign_projection
#print axioms vector_nonneg
#print axioms sumL_addMap
#print axioms sign_list
#print axioms expect_list
#print axioms indicator_sum
#print axioms finite_projection
end
end InradiusVectorWalk

