import ThermalPauli
import ThermalCircuit
import ThermalTrace
import ThermalCoefficient
namespace ThermalPauliCoefficient
open ThermalPauli ThermalCircuit ThermalTrace ThermalCoefficient Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
def wordMask {m n:Nat}(site:Fin m→Fin n):List (Fin m)→Fin n→Bool
 | []=>fun _=>false
 | j::r=>fun i=>(site j==i)^^wordMask site r i
def cols {m n:Nat}(checks:List (Pauli n))(L:Pauli n)(site:Fin m→Fin n)(j:Fin m)(c:Fin checks.length):Bool:=
 symp (restrict L (fun i=>site j==i)) (checks.get c)
theorem mask_at_site {m n:Nat}(site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)
 (w:List (Fin m))(j:Fin m):wordMask site w (site j)=parity w j:=by
 induction w with
 |nil=>rfl
 |cons i r ih=>
   simp only[wordMask,parity_cons,ih]
   have hh:(site i==site j)=(i==j):=by
     by_cases h:i=j
     · subst i;simp
     · have hn:site i≠site j:=fun he=>h (hi i j he)
       rw[beq_eq_false_iff_ne.mpr hn,beq_eq_false_iff_ne.mpr h]
   rw[hh]
theorem sympOn_zero_mask {n:Nat}(L q:Pauli n)(w:List (Fin n)):
 sympOn (restrict L (fun _=>false)) q w=false:=by
 induction w with
 |nil=>rfl
 |cons i r ih=>
   simp only[sympOn,ih]
   change ((((L.x i&&false)&&q.z i)^^((L.z i&&false)&&q.x i))^^false)=false
   simp
theorem word_column_syndrome {m n:Nat}(checks:List (Pauli n))(L:Pauli n)
 (site:Fin m→Fin n)(w:List (Fin m))(c:Fin checks.length):
 wordSyn (cols checks L site) w c=symp (restrict L (wordMask site w)) (checks.get c):=by
 induction w with
 |nil=>exact (sympOn_zero_mask L (checks.get c) _).symm
 |cons j r ih=>
   simp only[wordSyn,sxor,cols,ih,wordMask]
   rw[←restrict_xor L (fun i=>site j==i) (wordMask site r),symp_mul]
theorem nodup_parity_mem {m:Nat}(w:List (Fin m))(hw:w.Nodup)(j:Fin m):
 parity w j=true↔j∈w:=by
 unfold parity
 rw[hw.count]
 by_cases h:j∈w <;> simp[h]
theorem nodup_prefix_syndrome_nonzero {m n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)(ha:∀j,active L (site j)=true)
 (w:List (Fin m))(hn:w.Nodup)(hpos:0<w.length)(hl:w.length<m):
 ∃c:Fin checks.length,wordSyn (cols checks L site) w c=true:=by
 classical
 obtain ⟨j,hj⟩:∃j:Fin m,j∈w:=by
   cases w with
   |nil=>simp at hpos
   |cons j r=>exact ⟨j,List.mem_cons_self⟩
 have hmiss:∃j:Fin m,j∉w:=by
   by_cases he:∃j:Fin m,j∉w
   · exact he
   · exfalso
     have hs:List.finRange m⊆w:=by
       intro j _
       by_cases h:j∈w
       · exact h
       · exact False.elim (he ⟨j,h⟩)
     have hh:=List.Nodup.length_le_of_subset (List.nodup_finRange m) hs
     rw[List.length_finRange] at hh
     omega
 obtain ⟨k,hk⟩:=hmiss
 have hJ:wordMask site w (site j)=true:=by
   rw[mask_at_site site hi w j]
   exact (nodup_parity_mem w hn j).mpr hj
 have hK:wordMask site w (site k)=false:=by
   rw[mask_at_site site hi w k]
   cases he:parity w k
   · rfl
   · exact False.elim (hk ((nodup_parity_mem w hn k).mp he))
 have hh:=minimum_logical_circuit checks S L hL hN hS hmin (wordMask site w) ⟨site j,ha j,hJ⟩ ⟨site k,ha k,hK⟩
 by_cases h:∃c:Fin checks.length,wordSyn (cols checks L site) w c=true
 · exact h
 · exfalso
   apply hh
   intro q hq
   obtain ⟨c,hc⟩:=List.get_of_mem hq
   have h0:wordSyn (cols checks L site) w c=false:=by
     cases hw:wordSyn (cols checks L site) w c
     · rfl
     · exact False.elim (h ⟨c,hw⟩)
   rw[word_column_syndrome, hc] at h0
   exact h0
theorem physical_permutation_prefix_nonzero {m n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)(ha:∀j,active L (site j)=true):
 ∀w,w∈perms m→∀k,0<k→k<m→∃i,wordSyn (cols checks L site) (w.take k) i=true:=by
 intro w hw k hk hl
 obtain ⟨hLen,hNodu⟩:=(mem_perms_iff m w).mp hw
 have hLenTake:(w.take k).length=k:=by rw[List.length_take,hLen,Nat.min_eq_left (by omega)]
 exact nodup_prefix_syndrome_nonzero checks S L hL hN hS hmin site hi ha
    (w.take k) (List.Nodup.sublist (List.take_sublist k w) hNodu) (by omega) (by omega)
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem physical_coefficient_shift_nonidentity {m n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)(ha:∀j,active L (site j)=true)
 (b:Fin checks.length→K)(hb:∀i,0<b i)
 (Good:(Fin checks.length→K)→Prop)(hGood:∀s b,Good b→Good (ThermalTrace.flip s b))(hb0:Good b)
 (orbit:List (List (Fin m)))(ho:orbit≠[])
 (htrace:(orbit.map (fun w=>coefficient (cols checks L site)
   (ThermalTrace.flip (wordSyn (cols checks L site) w) b))).sum=0):
 ∃j:Fin m,∀s:Fin checks.length→Bool,∃b':Fin checks.length→K,Good b'∧
 coefficient (cols checks L site) (ThermalTrace.flip (sxor s (cols checks L site j)) b')≠
 coefficient (cols checks L site) (ThermalTrace.flip s b'):=by
 apply coefficient_shift_nonidentity (cols checks L site) b hb _ Good hGood hb0 orbit ho htrace
 exact physical_permutation_prefix_nonzero checks S L hL hN hS hmin site hi ha
end ThermalPauliCoefficient
#print axioms ThermalPauliCoefficient.word_column_syndrome
#print axioms ThermalPauliCoefficient.physical_permutation_prefix_nonzero
#print axioms ThermalPauliCoefficient.physical_coefficient_shift_nonidentity
