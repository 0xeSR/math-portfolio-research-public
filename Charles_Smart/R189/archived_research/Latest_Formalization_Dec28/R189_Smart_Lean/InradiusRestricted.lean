import InradiusDirection
namespace InradiusRestricted
open Lean.Grind SandpileGrid SandpileField WilliamsPolynomial DictionaryFinite InradiusDirection SmartMatrixLimit SmartRealCompactness SmartSupConvolution
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
theorem intList_mem_iff (N:Nat)(q:Int):q∈intList N↔-(N:Int)≤q∧q≤(N:Int):=by
 constructor
 · intro h
   unfold intList at h
   obtain ⟨i,hi⟩:=List.mem_ofFn.mp h
   have hh:=i.isLt
   change (i.val:Int)-(N:Int)=q at hi
   omega
 · intro h;exact intList_mem N q h.1 h.2
theorem intList_nodup (N:Nat):(intList N).Nodup:=by
 rw[List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
 intro i j hi hj hlt
 unfold intList at *
 rw[List.getElem_ofFn,List.getElem_ofFn]
 change (i:Int)-(N:Int)≠(j:Int)-(N:Int)
 omega
theorem vectors_mem_iff (d N:Nat)(q:Fin d→Int):q∈vectors d N↔∀i,-(N:Int)≤q i∧q i≤(N:Int):=by
 constructor
 · intro h
   induction d with
   | zero=>intro i;exact Fin.elim0 i
   | succ d ih=>
     unfold vectors at h
     obtain ⟨a,ha,hA⟩:=List.mem_flatMap.mp h
     obtain ⟨r,hr,he⟩:=List.mem_map.mp hA
     rw[←he]
     intro i
     refine Fin.cases (motive:=fun i=>-(N:Int)≤Fin.cases a r i∧Fin.cases a r i≤(N:Int)) ?_ ?_ i
     · exact (intList_mem_iff N a).1 ha
     · intro i;exact ih r hr i
 · exact vectors_mem d N q
theorem vectors_nodup (d N:Nat):(vectors d N).Nodup:=by
 induction d with
 | zero=>unfold vectors;exact List.nodup_cons.mpr ⟨by simp,List.nodup_nil⟩
 | succ d ih=>
   unfold vectors
   rw[List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
   constructor
   · intro a ha
     rw[List.pairwise_map]
     have h:=List.nodup_iff_pairwise_ne.mp ih
     apply h.imp
     intro q r hqr he
     apply hqr
     funext i
     have hh:=congrFun he i.succ
     exact hh
   · have h:=List.nodup_iff_pairwise_ne.mp (intList_nodup N)
     apply h.imp
     intro a b hab x hx y hy he
     obtain ⟨q,hq,hQ⟩:=List.mem_map.mp hx
     obtain ⟨r,hr,hR⟩:=List.mem_map.mp hy
     rw[←hQ,←hR] at he
     have h0:=congrFun he 0
     exact hab h0
def sumL : List K→K
 | []=>0
 | a::as'=>a+sumL as'
theorem sumL_nonpos (L:List K)(h:∀a∈L,a≤0):sumL L≤0:=by
 induction L with
 | nil=>change (0:K)≤0;grind
 | cons a as' ih=>
   have ha:=h a (List.mem_cons_self)
   have hT:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   change a+sumL as'≤0
   grind
theorem sumL_zero (L:List K)(h:∀a∈L,a=0):sumL L=0:=by
 induction L with
 | nil=>rfl
 | cons a as' ih=>
   have ha:=h a List.mem_cons_self
   have ht:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   change a+sumL as'=0
   rw[ha,ht];grind
noncomputable def coeffTerm {d:Nat}(c:(Fin d→Int)→K)(p:Vec (K:=K) d)(q:Fin d→Int):K:=by
 classical
 exact if q≠(fun _=>0)∧intDot p q=0 then c q else 0
noncomputable def orthPartial {d:Nat}(c:(Fin d→Int)→K)(p:Vec (K:=K) d)(N:Nat):K:=
 c (fun _=>0)+sumL ((vectors d N).map (coeffTerm c p))
theorem term_nonpos {d:Nat}(c:(Fin d→Int)→K)(hc:∀q,q≠(fun _=>0)→c q≤0)(p:Vec (K:=K) d)(q:Fin d→Int):
 coeffTerm c p q≤0:=by
 unfold coeffTerm
 split
 next h=>exact hc q h.1
 next=>grind
theorem partial_bound {d:Nat}(c:(Fin d→Int)→K)(hc:∀q,q≠(fun _=>0)→c q≤0)(p:Vec (K:=K) d)(N:Nat):
 orthPartial c p N≤c (fun _=>0):=by
 unfold orthPartial
 have h:=sumL_nonpos ((vectors d N).map (coeffTerm c p)) (by
   intro a ha
   obtain ⟨q,hq,he⟩:=List.mem_map.mp ha
   rw[←he]
   exact term_nonpos c hc p q)
 grind
theorem partial_generic {d:Nat}(c:(Fin d→Int)→K)(p:Vec (K:=K) d)
 (hg:∀q:Fin d→Int,intDot p q=0→q=(fun _=>0))(N:Nat):
 orthPartial c p N=c (fun _=>0):=by
 unfold orthPartial
 have h:=sumL_zero ((vectors d N).map (coeffTerm c p)) (by
   intro a ha
   obtain ⟨q,hq,he⟩:=List.mem_map.mp ha
   rw[←he]
   unfold coeffTerm
   split
   next h=>exact False.elim (h.1 (hg q h.2))
   next=>rfl)
 rw[h];grind
theorem orth_sum_bound {d:Nat}(c:(Fin d→Int)→K)(hc:∀q,q≠(fun _=>0)→c q≤0)
 (p:Vec (K:=K) d)(C:K)(hC:Conv (orthPartial c p) C):C≤c (fun _=>0):=
 conv_le _ _ _ _ hC (conv_const _) (partial_bound c hc p)
theorem orth_sum_generic {d:Nat}(c:(Fin d→Int)→K)(p:Vec (K:=K) d)(C:K)(hC:Conv (orthPartial c p) C)
 (hg:∀q:Fin d→Int,intDot p q=0→q=(fun _=>0)):C=c (fun _=>0):=by
 have he:orthPartial c p=fun _=>c (fun _=>0):=funext (partial_generic c p hg)
 rw[he] at hC
 exact KenyonRealRootStability.conv_unique _ _ _ hC (conv_const _)
#print axioms intList_mem_iff
#print axioms intList_nodup
#print axioms vectors_mem_iff
#print axioms vectors_nodup
#print axioms sumL_nonpos
#print axioms sumL_zero
#print axioms term_nonpos
#print axioms partial_bound
#print axioms partial_generic
#print axioms orth_sum_bound
#print axioms orth_sum_generic
end InradiusRestricted

