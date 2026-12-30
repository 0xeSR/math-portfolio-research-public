import ThermalTrace
import ThermalCircuit
namespace ThermalCoefficient
open Lean.Grind ThermalTrace ThermalCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def words (n:Nat):Nat→List (List (Fin n))
 |0=>[[]]
 |k+1=>(List.finRange n).flatMap (fun i=>(words n k).map (fun w=>i::w))
def perms (n:Nat):List (List (Fin n)):=(words n n).filter (fun w=>decide w.Nodup)
theorem mem_words (n k:Nat)(w:List (Fin n)):w∈words n k↔w.length=k:=by
 induction k generalizing w with
 |zero=>simp[words]
 |succ k ih=>
   cases w with
   |nil=>simp[words]
   |cons i r=>
     constructor
     · intro h
       unfold words at h
       rw[List.mem_flatMap] at h
       obtain ⟨j,hj,hr⟩:=h
       rw[List.mem_map] at hr
       obtain ⟨v,hv,he⟩:=hr
       have hh:=List.cons.inj he
       obtain ⟨_,rfl⟩:=hh
       have hL: v.length=k:=(ih v).mp hv
       simp[hL]
     · intro h
       unfold words
       rw[List.mem_flatMap]
       refine ⟨i,List.mem_finRange i,?_⟩
       rw[List.mem_map]
       exact ⟨r,(ih r).mpr (by simp_all),rfl⟩
theorem mem_perms_iff (n:Nat)(w:List (Fin n)):w∈perms n↔w.length=n∧w.Nodup:=by
 simp only[perms,List.mem_filter,mem_words,decide_eq_true_eq]
theorem perms_nonempty (n:Nat):perms n≠[]:=by
 have h:(List.finRange n)∈perms n:=(mem_perms_iff n _).mpr ⟨List.length_finRange,List.nodup_finRange n⟩
 intro he
 rw[he] at h
 exact List.not_mem_nil h
theorem permlist_actual_perm (n:Nat)(w:List (Fin n))(hw:w∈perms n):w.Perm (List.finRange n):=by
 obtain ⟨hlen,hn⟩:=(mem_perms_iff n w).mp hw
 have hmem:∀i:Fin n,i∈w:=by
   intro i
   by_cases hi:i∈w
   · exact hi
   · exfalso
     have hh: (i::w).Nodup:=List.nodup_cons.mpr ⟨hi,hn⟩
     have h:=List.Nodup.length_le_of_subset hh (show i::w ⊆ List.finRange n from fun j _=>List.mem_finRange j)
     rw[List.length_finRange,List.length_cons,hlen] at h
     omega
 exact (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).mpr
   (fun j=>⟨fun _=>List.mem_finRange j,fun _=>hmem j⟩)
def denomProd {m r:Nat}(cols:Fin m→Fin r→Bool)(b:Fin r→K)(w:List (Fin m)):K:=
 ((List.range (m-1)).map (fun k=>(energy (wordSyn cols (w.take (k+1))) b)⁻¹)).prod
def coefficient {m r:Nat}(cols:Fin m→Fin r→Bool)(b:Fin r→K):K:=
 -2*((perms m).map (denomProd cols b)).sum
theorem list_prod_pos {X:Type}(xs:List X)(f:X→K)(hf:∀x,x∈xs→0<f x):
 0<(xs.map f).prod:=by
 induction xs with
 |nil=>simp;grind
 |cons a r ih=>
   have ha:=hf a (List.mem_cons_self)
   have hr:=ih (fun x hx=>hf x (List.mem_cons_of_mem _ hx))
   simp only[List.map_cons,List.prod_cons]
   exact OrderedRing.mul_pos ha hr
theorem list_sum_pos {X:Type}(xs:List X)(f:X→K)(hf:∀x,x∈xs→0<f x)(hne:xs≠[]):
 0<(xs.map f).sum:=by
 induction xs with
 |nil=>contradiction
 |cons a r ih=>
   have ha:=hf a List.mem_cons_self
   simp only[List.map_cons,List.sum_cons]
   by_cases he:r=[]
   · subst r;simp;grind
   · have hr:=ih (fun x hx=>hf x (List.mem_cons_of_mem _ hx)) he
     grind
theorem denomProd_pos {m r:Nat}(cols:Fin m→Fin r→Bool)(b:Fin r→K)(w:List (Fin m))
 (hb:∀i,0<b i)
 (hprefix:∀k,0<k→k<m→∃i,wordSyn cols (w.take k) i=true):
 0<denomProd cols b w:=by
 unfold denomProd
 apply list_prod_pos
 intro k hk
 have hm:=List.mem_range.mp hk
 have hE:=positive_energy (wordSyn cols (w.take (k+1))) b hb (hprefix (k+1) (by omega) (by omega))
 exact Field.IsOrdered.inv_pos_iff.mpr hE
theorem coefficient_nonzero {m r:Nat}(cols:Fin m→Fin r→Bool)(b:Fin r→K)(hb:∀i,0<b i)
 (hprefix:∀w,w∈perms m→∀k,0<k→k<m→∃i,wordSyn cols (w.take k) i=true):
 coefficient cols b<0:=by
 have hp:=list_sum_pos (perms m) (denomProd cols b)
    (fun w hw=>denomProd_pos cols b w hb (hprefix w hw)) (perms_nonempty m)
 unfold coefficient
 grind
theorem coefficient_shift_nonidentity {m r:Nat}(cols:Fin m→Fin r→Bool)(b:Fin r→K)(hb:∀i,0<b i)
 (hprefix:∀w,w∈perms m→∀k,0<k→k<m→∃i,wordSyn cols (w.take k) i=true)
 (Good:(Fin r→K)→Prop)(hGood:∀s b,Good b→Good (ThermalTrace.flip s b))(hb0:Good b)
 (orbit:List (List (Fin m)))(ho:orbit≠[])
 (htrace:(orbit.map (fun w=>coefficient cols (ThermalTrace.flip (wordSyn cols w) b))).sum=0):
 ∃j:Fin m,∀s:Fin r→Bool,∃b':Fin r→K,Good b'∧
 coefficient cols (ThermalTrace.flip (sxor s (cols j)) b')≠coefficient cols (ThermalTrace.flip s b'):=by
 exact trace_uniform_on_domain cols (coefficient cols) Good hGood orbit ho b hb0
    (by have h:=coefficient_nonzero cols b hb hprefix;grind) htrace
end ThermalCoefficient
#print axioms ThermalCoefficient.mem_perms_iff
#print axioms ThermalCoefficient.permlist_actual_perm
#print axioms ThermalCoefficient.coefficient_nonzero
#print axioms ThermalCoefficient.coefficient_shift_nonidentity
