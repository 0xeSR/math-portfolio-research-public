import InradiusActualSeries
namespace InradiusActualResolution
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass DictionaryFinite InradiusDirection InradiusRestricted InradiusAxisExpect InradiusOneAxis InradiusProjection InradiusVectorWalk InradiusExact InradiusProjectionSeries InradiusActualSeries SmartMatrixLimit SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
theorem sumL_perm (L M:List K)(h:L.Perm M):sumL L=sumL M:=by
 induction h with
 | nil=>rfl
 | cons a h ih=>change a+sumL _=a+sumL _;rw[ih]
 | swap a b L=>change b+(a+sumL L)=a+(b+sumL L);grind
 | trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem nonpos_subset {A:Type}[DecidableEq A](L M:List A)(hn:L.Nodup)(hM:M.Nodup)(hSub:∀a∈L,a∈M)
 (f:A→K)(hf:∀a∈M,f a≤0):
 sumL (M.map f)≤sumL (L.map f):=by
 induction L generalizing M with
 | nil=>
   change sumL (M.map f)≤0
   apply sumL_nonpos
   intro a ha
   obtain ⟨b,hb,he⟩:=List.mem_map.mp ha
   rw[←he]
   exact hf b hb
 | cons a L ih=>
   obtain ⟨ha,hL⟩:=List.nodup_cons.mp hn
   have haM:=hSub a List.mem_cons_self
   have hP:=List.perm_cons_erase haM
   have hE:=sumL_perm _ _ (hP.map f)
   have hM':=(hM.erase a)
   have hSub':∀b∈L,b∈M.erase a:=by
     intro b hb
     have hB:b≠a:=by intro he;rw[he] at hb;exact ha hb
     exact (List.mem_erase_of_ne hB).2 (hSub b (List.mem_cons_of_mem _ hb))
   have hF':∀b∈M.erase a,f b≤0:=fun b hb=>hf b (List.mem_of_mem_erase hb)
   have h:=ih (M.erase a) hL hM' hSub' hF'
   change sumL (M.map f)≤f a+sumL (L.map f)
   rw[hE]
   change f a+sumL ((M.erase a).map f)≤f a+sumL (L.map f)
   grind
noncomputable def orthList {d:Nat}(p:Fin d→K)(N:Nat):List (Fin d→Int):=by
 classical
 exact (vectors d N).filter (fun q=>@decide (q≠(fun _=>0)∧intDot p q=0) (Classical.propDecidable _))
theorem orthList_mem {d:Nat}(p:Fin d→K)(N:Nat)(q:Fin d→Int):
 q∈orthList p N↔q∈vectors d N∧q≠(fun _=>0)∧intDot p q=0:=by
 classical
 unfold orthList
 rw[List.mem_filter]
 simp
theorem orthList_nodup {d:Nat}(p:Fin d→K)(N:Nat):(orthList p N).Nodup:=by
 unfold orthList
 exact (vectors_nodup d N).filter _
theorem term_as_filter {d:Nat}(c:(Fin d→Int)→K)(p:Fin d→K)(L:List (Fin d→Int)):
 sumL (L.map (coeffTerm c p))=sumL ((L.filter (fun q=>@decide (q≠(fun _=>0)∧intDot p q=0) (Classical.propDecidable _))).map c):=by
 classical
 induction L with
 | nil=>rfl
 | cons a L ih=>
   change coeffTerm c p a+sumL (L.map (coeffTerm c p))=_
   rw[ih]
   unfold coeffTerm
   by_cases ha:a≠(fun _=>0)∧intDot p a=0
   · rw[if_pos ha,List.filter_cons,show @decide _ (Classical.propDecidable _) = true from @_root_.decide_eq_true _ (Classical.propDecidable _) ha]
     rfl
   · rw[if_neg ha,List.filter_cons,show @decide _ (Classical.propDecidable _) = false from (@decide_eq_false_iff_not _ (Classical.propDecidable _)).2 ha]
     change (0:K)+sumL _=sumL _
     grind
theorem orthList_identity {d:Nat}(c:(Fin d→Int)→K)(p:Fin d→K)(N:Nat):
 orthPartial c p N=c (fun _=>0)+sumL ((orthList p N).map c):=by
 unfold orthPartial orthList
 rw[term_as_filter]
theorem projection_nonzero {d:Nat}(p:Fin d→K)(hp:p≠(fun _=>0)):∃i,p i≠0:=by
 classical
 by_cases h:∃i,p i≠0
 · exact h
 · exfalso
   apply hp
   funext i
   by_cases hi:p i=0
   · exact hi
   · exact False.elim (h ⟨i,hi⟩)
theorem orthPartial_lower {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K)(hp:p≠(fun _=>0))(N:Nat):
 coefficient sup hd (fun _=>0)-6*n d≤orthPartial (coefficient sup hd) p N:=by
 obtain ⟨i,hi⟩:=projection_nonzero p hp
 rw[orthList_identity]
 have h:=finite_coefficient_bound sup hd p i hi 0 (orthList p N) (orthList_nodup p N) (fun q hq=>((orthList_mem p N q).1 hq).2.2)
 grind
theorem orthPartial_antitone {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K):
 AntitoneSeq (orthPartial (coefficient sup hd) p):=by
 classical
 intro a b hab
 rw[orthList_identity,orthList_identity]
 have hs:∀q∈orthList p a,q∈orthList p b:=by
   intro q hq
   have h:=(orthList_mem p a q).1 hq
   apply (orthList_mem p b q).2
   refine ⟨(vectors_mem_iff d b q).2 ?_,h.2⟩
   intro i
   have h1:=(vectors_mem_iff d a q).1 h.1 i
   omega
 have h:=nonpos_subset (orthList p a) (orthList p b) (orthList_nodup p a) (orthList_nodup p b) hs (coefficient sup hd) (fun q _=>coefficient_nonpos sup hd q)
 grind
theorem actual_restricted_convergence {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K)(hp:p≠(fun _=>0)):
 ∃C:K,Conv (orthPartial (coefficient sup hd) p) C:=
 antitone_converges sup _ (orthPartial_antitone sup hd p) ⟨coefficient sup hd (fun _=>0)-6*n d,fun N=>orthPartial_lower sup hd p hp N⟩
noncomputable def actualC {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K):K:=by
 classical
 exact if hp:p≠(fun _=>0) then Classical.choose (actual_restricted_convergence sup hd p hp) else coefficient sup hd (fun _=>0)
theorem actualC_conv {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(p:Fin d→K)(hp:p≠(fun _=>0)):
 Conv (orthPartial (coefficient sup hd) p) (actualC sup hd p):=by
 unfold actualC
 rw[dif_pos hp]
 exact Classical.choose_spec (actual_restricted_convergence sup hd p hp)
theorem actual_series_inradius {d:Nat}(sup:SupExists (K:=K))(hd:0<d)(E:ExpModel (K:=K))(logD:K)(hLog:E.E logD=2*n d):
 admissible E (actualC sup hd) (radius E logD (coefficient sup hd))∧
 ∀r:K,admissible E (actualC sup hd) r→r≤radius E logD (coefficient sup hd):=
 InradiusExact.inradius sup hd E logD hLog _ (fun q _=>coefficient_nonpos sup hd q) _ (actualC_conv sup hd)
#print axioms sumL_perm
#print axioms nonpos_subset
#print axioms orthList_mem
#print axioms orthList_nodup
#print axioms term_as_filter
#print axioms orthList_identity
#print axioms projection_nonzero
#print axioms orthPartial_lower
#print axioms orthPartial_antitone
#print axioms actual_restricted_convergence
#print axioms actualC_conv
#print axioms actual_series_inradius
end InradiusActualResolution

