import ThermalPauliCoefficient
import ThermalCycleTrace
namespace ThermalPhysicalTrace
open ThermalPauli ThermalCircuit ThermalTrace ThermalCoefficient ThermalPauliCoefficient ThermalCycleTrace ThermalSyndromeCycles Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
theorem restriction_full {n:Nat}(L:Pauli n)(mask:Fin n→Bool)
 (h:∀i,active L i=true→mask i=true):restrict L mask=L:=by
 apply pauli_ext
 · intro i
   change (L.x i&&mask i)=L.x i
   cases he:L.x i
   · simp
   · have ha:active L i=true:=by unfold active;rw[he];rfl
     rw[h i ha]
     rfl
 · intro i
   change (L.z i&&mask i)=L.z i
   cases he:L.z i
   · simp
   · have ha:active L i=true:=by unfold active;rw[he];simp
     rw[h i ha]
     rfl
theorem physical_full_perm_zero {m n:Nat}(checks:List (Pauli n))(L:Pauli n)
 (hL:centralizes checks L)(site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)
 (hComplete:∀i,active L i=true→∃j,site j=i)
 (w:List (Fin m))(hw:w∈perms m):
 wordSyn (cols checks L site) w=(fun _=>false):=by
 have hN: w.Nodup:=((mem_perms_iff _ _).mp hw).2
 have hW:=permlist_actual_perm _ _ hw
 have hMask:∀i,active L i=true→wordMask site w i=true:=by
   intro i ha
   obtain ⟨j,hj⟩:=hComplete i ha
   rw[←hj,mask_at_site site hi w j]
   apply (nodup_parity_mem w hN j).mpr
   exact hW.mem_iff.mpr (List.mem_finRange j)
 have he:=restriction_full L (wordMask site w) hMask
 funext c
 rw[word_column_syndrome,he]
 exact hL _ (checks.get_mem c)
theorem physical_short_nonzero {m n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)(ha:∀j,active L (site j)=true)
 (w:List (Fin m))(hn:w.Nodup)(hp:0<w.length)(hl:w.length<m):
 wordSyn (cols checks L site) w≠(fun _=>false):=by
 obtain ⟨c,hc⟩:=nodup_prefix_syndrome_nonzero checks S L hL hN hS hmin site hi ha w hn hp hl
 intro h
 rw[h] at hc
 contradiction
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableEq K]
theorem physical_trace_cancel {m n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)(ha:∀j,active L (site j)=true)
 (hComplete:∀i,active L i=true→∃j,site j=i)
 (b:Fin checks.length→K)(hm:2≤m)(hr:regular b):
 ((orbit (cols checks L site)).map
    (fun s=>coefficient (cols checks L site) (ThermalTrace.flip s b))).sum=0:=by
 exact trace_cancel (cols checks L site) b hm hr
  (physical_short_nonzero checks S L hL hN hS hmin site hi ha)
  (physical_full_perm_zero checks L hL site hi hComplete)
theorem physical_uniform_label_uncond_trace {m n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (site:Fin m→Fin n)(hi:∀a b,site a=site b→a=b)(ha:∀j,active L (site j)=true)
 (hComplete:∀i,active L i=true→∃j,site j=i)
 (b0:Fin checks.length→K)(hm:2≤m)(hr:regular b0)(hb:∀i,0<b0 i):
 ∃j:Fin m,∀s:Fin checks.length→Bool,∃b:Fin checks.length→K,regular b∧
 coefficient (cols checks L site) (ThermalTrace.flip (sxor s (cols checks L site j)) b)≠
 coefficient (cols checks L site) (ThermalTrace.flip s b):=by
 exact uniform_label_from_cycles (cols checks L site) b0 hm hr hb
  (physical_short_nonzero checks S L hL hN hS hmin site hi ha)
  (physical_full_perm_zero checks L hL site hi hComplete)
end ThermalPhysicalTrace
#print axioms ThermalPhysicalTrace.physical_full_perm_zero
#print axioms ThermalPhysicalTrace.physical_trace_cancel
#print axioms ThermalPhysicalTrace.physical_uniform_label_uncond_trace

