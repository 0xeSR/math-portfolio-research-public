import R199Simple
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Repaired
open GilbertCliqueCut R199Physical R199Simple
variable {I : Inst}

def allREdges (I : Inst) : List (RE I) :=
  (allEdges I).map RE.old ++ ((List.finRange (I.K+1)).flatMap fun j =>
    [RE.pend j false,RE.pend j true,RE.heavy j])

def allRVertices (I : Inst) : List (RV I) :=
  (allVertices I).map RV.old ++ ((List.finRange (I.K+1)).flatMap fun j =>
    [RV.leaf j false,RV.leaf j true])

theorem allREdges_mem (e : RE I) : e ∈ allREdges I ↔ rvalid e := by
  cases e with
  | old e => simp [allREdges,rvalid,allEdges_mem]
  | pend j b => cases b <;> simp [allREdges,rvalid,List.mem_flatMap,List.mem_finRange]
  | heavy j => simp [allREdges,rvalid,List.mem_flatMap,List.mem_finRange]

theorem re_endpoints_finite (e : RE I) (he : rvalid e) :
    rsrc e ∈ allRVertices I ∧ rdst e ∈ allRVertices I := by
  cases e with
  | old e =>
    have hh := every_edge_endpoints_finite e he
    simp [rsrc,rdst,allRVertices,hh.1,hh.2]
  | pend j b => cases b <;> simp [allRVertices,rsrc,rdst,allVertices,allMain,List.mem_flatMap,List.mem_finRange]
  | heavy j => simp [allRVertices,rsrc,rdst,List.mem_flatMap,List.mem_finRange]

def SameRPair (u v x y : RV I) : Prop := (u=x ∧ v=y) ∨ (u=y ∧ v=x)

theorem repaired_pair_injective (e f : RE I) (he : rvalid e) (hf : rvalid f)
    (h : SameRPair (rsrc e) (rdst e) (rsrc f) (rdst f)) : e=f := by
  cases e with
  | old e =>
    cases f with
    | old f =>
      have h' : SamePair (esrc e) (edst e) (esrc f) (edst f) := by
        simpa [SameRPair,SamePair,rsrc,rdst] using h
      rw [edge_pair_injective e f he hf h']
    | pend j b => simp [SameRPair,rsrc,rdst] at h
    | heavy j => simp [SameRPair,rsrc,rdst] at h
  | pend j b =>
    cases f with
    | old e => simp [SameRPair,rsrc,rdst] at h
    | pend k c =>
      simp [SameRPair,rsrc,rdst] at h
      obtain ⟨⟨hj,hb⟩,_⟩ := h
      subst k; subst c; rfl
    | heavy k => simp [SameRPair,rsrc,rdst] at h
  | heavy j =>
    cases f with
    | old e => simp [SameRPair,rsrc,rdst] at h
    | pend k b => simp [SameRPair,rsrc,rdst] at h
    | heavy k => simp [SameRPair,rsrc,rdst] at h; subst k; rfl

theorem actual_two_weights (e : RE I) (he : rvalid e) :
    wt e=2 ∨ wt e=2*I.ell+5 := by
  cases e <;> simp [wt]

theorem both_weights_present (I : Inst) :
    ∃ e f : RE I, rvalid e ∧ rvalid f ∧ wt e=2 ∧ wt f=2*I.ell+5 ∧ wt e≠wt f := by
  let j : Fin (I.K+1) := ⟨0,by omega⟩
  refine ⟨RE.pend j false,RE.heavy j,trivial,trivial,rfl,rfl,?_⟩
  simp [wt]

#print axioms allREdges_mem
#print axioms re_endpoints_finite
#print axioms repaired_pair_injective
#print axioms actual_two_weights
#print axioms both_weights_present
end R199Repaired

