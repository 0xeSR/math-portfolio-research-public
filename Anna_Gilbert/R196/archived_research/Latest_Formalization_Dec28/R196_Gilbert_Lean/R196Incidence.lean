import R196Local
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R196Incidence
open GilbertSix R196Local
variable {N M : Nat}

def chainLabel (i : Fin 6) : LEdge :=
  if i=0 then .c0 else if i=1 then .c1 else if i=2 then .c2 else
  if i=3 then .c3 else if i=4 then .c4 else .c5

def portLabel (p : Fin 3) : LEdge := if p=0 then .port0 else if p=1 then .port1 else .port2

theorem chainLabel_ends (i : Fin 6) : R196Local.ends (chainLabel i)=(ci i,cj i) := by decide +revert

theorem portLabel_ends (p : Fin 3) : R196Local.ends (portLabel p)=(A p,B p) := by decide +revert

theorem chainLabel_injective (i j : Fin 6) : chainLabel i=chainLabel j → i=j := by decide +revert

theorem portLabel_injective (p q : Fin 3) : portLabel p=portLabel q → p=q := by decide +revert

theorem labels_separate (i : Fin 6) (p : Fin 3) :
    chainLabel i≠.heavy ∧ chainLabel i≠portLabel p ∧ portLabel p≠.heavy := by decide +revert

def localAt (H : Host N M) (e : E N M) : Option (Fin N × LEdge) :=
  match e with
  | .chain v i => some (v,chainLabel i)
  | .heavy v => some (v,.heavy)
  | .port e r => some (H.atVertex e r,portLabel (H.port e r))
  | _ => none

theorem localAt_ends (H : Host N M) (e : E N M) (v : Fin N) (l : LEdge)
    (h : localAt H e=some (v,l)) :
    GilbertSix.ends H e=(V.loc v (R196Local.ends l).1,V.loc v (R196Local.ends l).2) := by
  cases e <;> simp [localAt] at h
  · obtain ⟨rfl,rfl⟩ := h
    simp [GilbertSix.ends,chainLabel_ends]
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · obtain ⟨rfl,rfl⟩ := h
    simp [GilbertSix.ends,portA,portB,portLabel_ends]

theorem localAt_unique (H : Host N M) (e f : E N M) (v : Fin N) (l : LEdge)
    (he : localAt H e=some (v,l)) (hf : localAt H f=some (v,l)) : e=f := by
  cases e <;> cases f <;> simp [localAt] at he hf
  · obtain ⟨hev,hel⟩ := he
    obtain ⟨hfv,hfl⟩ := hf
    have hi := chainLabel_injective _ _ (hel.trans hfl.symm)
    subst_vars; rfl
  · exact False.elim ((labels_separate _ 0).1 (he.2.trans hf.2.symm))
  · exact False.elim ((labels_separate _ _).2.1 (he.2.trans hf.2.symm))
  · exact False.elim ((labels_separate _ 0).1 (hf.2.trans he.2.symm))
  · simp_all
  · exact False.elim ((labels_separate 0 _).2.2 (hf.2.trans he.2.symm))
  · exact False.elim ((labels_separate _ _).2.1 (hf.2.trans he.2.symm))
  · exact False.elim ((labels_separate 0 _).2.2 (he.2.trans hf.2.symm))
  · have hh := H.port_distinct _ _ _ _ (he.1.trans hf.1.symm)
      (portLabel_injective _ _ (he.2.trans hf.2.symm))
    obtain ⟨rfl,rfl⟩ := hh
    rfl

section Field
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem actual_local_edges_disjoint (H : Host N M) (e f : E N M) (v : Fin N) (l l' : LEdge)
    (he : localAt H e=some (v,l)) (hf : localAt H f=some (v,l'))
    (hne : e≠f) (t u : K) (ht0 : 0<t) (ht1 : t<1) (hu0 : 0<u) (hu1 : u<1) :
    point l t ≠ point l' u := by
  apply open_segment_disjoint _ _ _ _ _ ht0 ht1 hu0 hu1
  intro h
  subst l'
  exact hne (localAt_unique H e f v l he hf)

theorem actual_local_vertex_avoids_open_edge (H : Host N M) (e : E N M) (v : Fin N)
    (l : LEdge) (he : localAt H e=some (v,l)) (i : Fin 7) (t : K) (ht0 : 0<t) (ht1 : t<1) :
    pos (K:=K) i ≠ point l t := no_vertex_in_open_segment l i t ht0 ht1

end Field

#print axioms chainLabel_ends
#print axioms portLabel_ends
#print axioms chainLabel_injective
#print axioms portLabel_injective
#print axioms labels_separate
#print axioms localAt_ends
#print axioms localAt_unique
#print axioms actual_local_edges_disjoint
#print axioms actual_local_vertex_avoids_open_edge
end R196Incidence

