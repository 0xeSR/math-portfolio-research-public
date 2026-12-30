import GilbertCliqueCut
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Physical
open GilbertCliqueCut
variable {I : Inst}

def forGad (g : Gad I) : List (HE I) :=
  [HE.start g, HE.fin g] ++
    (List.finRange I.m).map (HE.byp g) ++
    (List.finRange (I.m+1)).map (HE.jump g) ++
    (List.finRange I.m).map (HE.enda g) ++
    (List.finRange I.m).map (HE.endb g)

def allHard (I : Inst) : List (HE I) :=
  (allGads I).flatMap forGad

def allEdges (I : Inst) : List (E I) :=
  ((allGads I).flatMap fun g => (List.range (2*I.m+1)).map (E.ce g)) ++
  ((List.finRange I.u).map E.xe) ++
  ((allHard I).flatMap fun e =>
    (List.finRange (I.K+1)).flatMap fun c =>
      (List.range (len e)).map (E.hard e c))

theorem forGad_mem (e : HE I) (g : Gad I) : e ∈ forGad g ↔ e.gad=g := by
  cases e <;> simp [forGad,HE.gad,List.mem_map,List.mem_finRange,eq_comm]

theorem allHard_mem (e : HE I) : e ∈ allHard I ↔ e.gad ∈ allGads I := by
  simp only [allHard,List.mem_flatMap]
  constructor
  · intro ⟨g,hg,he⟩
    rw [(forGad_mem e g).mp he]; exact hg
  · intro hg
    exact ⟨e.gad,hg,(forGad_mem e e.gad).mpr rfl⟩

theorem allEdges_mem (e : E I) : e ∈ allEdges I ↔ valid e := by
  cases e <;> simp [allEdges,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_finRange,valid,allHard_mem]
  · omega
  · constructor
    · intro ⟨a,ha,c,i,hi,he,hc,hi'⟩
      subst a; subst c; subst i; exact ⟨ha,hi⟩
    · intro ⟨he,hi⟩
      exact ⟨_,he,_,_,hi,rfl,rfl,rfl⟩

def allMain (I : Inst) : List (V I) :=
  [.main .S,.main .T] ++
  ((List.finRange I.u).map fun u => .main (.x u)) ++
  ((allGads I).flatMap fun g => (List.range (2*I.m+2)).map fun i => .main (.c g i))

def allVertices (I : Inst) : List (V I) :=
  allMain I ++ ((allHard I).flatMap fun e =>
    (List.finRange (I.K+1)).flatMap fun c =>
      (List.range (len e)).filterMap fun i =>
        if i=0 then none else some (.inner e c i))

theorem allMain_source (e : HE I) (hv : e.gad ∈ allGads I) : V.main (src e) ∈ allMain I := by
  cases e <;> simp [allMain,src,HE.gad] at hv ⊢ <;> try omega
  all_goals rename_i g r; exact ⟨hv,by have := r.isLt; omega⟩

theorem allMain_target (e : HE I) (hv : e.gad ∈ allGads I) : V.main (dst e) ∈ allMain I := by
  cases e <;> simp [allMain,dst,HE.gad] at hv ⊢ <;> try omega
  all_goals rename_i g r; exact ⟨hv,by have := r.isLt; omega⟩

theorem track_mem (e : HE I) (hv : e.gad ∈ allGads I) (c : Fin (I.K+1)) (i : Nat)
    (hi : i≤len e) : track e c i ∈ allVertices I := by
  unfold track
  split
  · exact List.mem_append_left _ (allMain_source e hv)
  split
  · exact List.mem_append_left _ (allMain_target e hv)
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨e,(allHard_mem e).mpr hv,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨c,List.mem_finRange _,?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_range.mpr (by omega),by simp_all⟩

theorem every_edge_endpoints_finite (e : E I) (he : valid e) :
    esrc e ∈ allVertices I ∧ edst e ∈ allVertices I := by
  cases e with
  | ce g i =>
    have hg := he.1
    have hi := he.2
    constructor <;> apply List.mem_append_left <;>
      simp [allMain,esrc,edst] <;> exact ⟨hg,by omega⟩
  | xe u => simp [allVertices,allMain,esrc,edst]
  | hard e c i =>
    exact ⟨track_mem e he.1 c i (by have := he.2; omega),
      track_mem e he.1 c (i+1) (by have := he.2; omega)⟩

#print axioms forGad_mem
#print axioms allHard_mem
#print axioms allEdges_mem
#print axioms allMain_source
#print axioms allMain_target
#print axioms track_mem
#print axioms every_edge_endpoints_finite
end R199Physical

