import R196PortCompiler
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R196Inventory
open GilbertSix R196PortCompiler
variable {N M : Nat}

theorem nodup_map {α β : Type} (f : α → β) (l : List α)
    (h : l.Nodup) (hinj : ∀ a b, f a=f b→a=b) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.imp fun hn he => hn (hinj _ _ he)

theorem nodup_flatMap {α β : Type} (f : α → List β) (l : List α) (h : l.Nodup)
    (hn : ∀ a, a ∈ l → (f a).Nodup)
    (hd : ∀ a b, a∈l → b∈l → a≠b → ∀ z, z∈f a→z∉f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.nodup_append]
    have hh := List.nodup_cons.mp h
    refine ⟨hn a (by simp),ih hh.2 (fun b hb => hn b (by simp [hb]))
      (fun b c hb hc hbc => hd b c (by simp [hb]) (by simp [hc]) hbc),?_⟩
    intro z hz w hw he
    subst w
    obtain ⟨b,hb,hzb⟩ := List.mem_flatMap.mp hw
    exact hd a b (by simp) (by simp [hb]) (fun e => hh.1 (e ▸ hb)) z hz hzb

theorem flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (f x).length=B) : (l.flatMap f).length=l.length*B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hh := ih (fun a ha => h a (by simp [ha]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    omega

def allInc (M : Nat) : List (Incidence M) :=
  (List.finRange M).flatMap fun e => [(e,false),(e,true)]

theorem allInc_mem (z : Incidence M) : z ∈ allInc M := by
  cases z with
  | mk e r => cases r <;> simp [allInc,List.mem_flatMap,List.mem_finRange]

theorem allInc_nodup (M : Nat) : (allInc M).Nodup := by
  unfold allInc
  apply nodup_flatMap _ _ (List.nodup_finRange _)
  · intro e he; simp
  · intro a b ha hb hne z hz
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz ⊢
    rcases hz with hz|hz <;> subst z <;> simp [hne]

def incidenceList (H : BareHost N M) (v : Fin N) : List (Incidence M) :=
  (allInc M).filter (fun z => decide (H.atVertex z.1 z.2=v))

theorem incidence_mem (H : BareHost N M) (v : Fin N) (z : Incidence M) :
    z∈incidenceList H v ↔ H.atVertex z.1 z.2=v := by
  simp [incidenceList,allInc_mem]

theorem incidence_nodup (H : BareHost N M) (v : Fin N) : (incidenceList H v).Nodup := by
  unfold incidenceList
  exact List.Nodup.sublist List.filter_sublist (allInc_nodup M)

def compileDegree (H : BareHost N M) (hdeg : ∀ v, (incidenceList H v).length≤3) : Host N M :=
  compile H ⟨incidenceList H,incidence_mem H,incidence_nodup H,hdeg⟩

def localVertices (N M : Nat) : List (V N M) :=
  (List.finRange N).flatMap fun v => (List.finRange 7).map (V.loc v)

def middleVertices (N M : Nat) : List (V N M) :=
  (List.finRange M).flatMap fun e => [V.mid e 0,V.mid e 1]

def vertices (N M : Nat) : List (V N M) := localVertices N M ++ middleVertices N M

theorem vertices_mem (v : V N M) : v ∈ vertices N M := by
  cases v with
  | loc v i => simp [vertices,localVertices,List.mem_flatMap,List.mem_map,List.mem_finRange]
  | mid e i =>
    have hi : i=0∨i=1 := by omega
    rcases hi with h|h <;> subst i <;> simp [vertices,middleVertices,List.mem_flatMap,List.mem_finRange]

theorem vertices_nodup (N M : Nat) : (vertices N M).Nodup := by
  unfold vertices
  rw [List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · unfold localVertices
    apply nodup_flatMap _ _ (List.nodup_finRange _)
    · intro a ha
      exact nodup_map _ _ (List.nodup_finRange _) (by intro i j h; cases h; rfl)
    · intro a b ha hb hne z hz h'
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨j,_,hh⟩ := List.mem_map.mp h'
      simp at hh
      exact hne hh.1.symm
  · unfold middleVertices
    apply nodup_flatMap _ _ (List.nodup_finRange _)
    · intro a ha; simp
    · intro a b ha hb hne z hz
      simp at hz
      rcases hz with hz|hz <;> subst z <;> simp [hne]
  · intro a ha b hb he
    obtain ⟨v,hv,hav⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,hi,hai⟩ := List.mem_map.mp hav
    obtain ⟨e,he',hbe⟩ := List.mem_flatMap.mp hb
    simp at hbe
    rcases hbe with hb'|hb' <;> subst a <;> subst b <;> contradiction

theorem vertex_count (N M : Nat) : (vertices N M).length=7*N+2*M := by
  unfold vertices localVertices middleVertices
  rw [List.length_append,flatMap_length_const _ _ 7,flatMap_length_const _ _ 2]
  · simp only [List.length_finRange]; omega
  · intro e he; rfl
  · intro v hv; simp

def localEdges (N M : Nat) : List (E N M) :=
  (List.finRange N).flatMap fun v => (List.finRange 6).map (E.chain v) ++ [E.heavy v]

def edgeStrips (N M : Nat) : List (E N M) :=
  (List.finRange M).flatMap fun e => [E.port e false,E.port e true,E.strip1 e,E.strip2 e,E.strip3 e,E.stripHeavy e]

def edges (N M : Nat) : List (E N M) := localEdges N M ++ edgeStrips N M

theorem edge_mem (e : E N M) : e ∈ edges N M := by
  cases e with
  | port e r => cases r <;> simp [edges,edgeStrips,List.mem_flatMap,List.mem_finRange]
  | _ => simp [edges,localEdges,edgeStrips,List.mem_flatMap,List.mem_map,List.mem_finRange]

theorem edge_count (N M : Nat) : (edges N M).length=7*N+6*M := by
  unfold edges localEdges edgeStrips
  rw [List.length_append,flatMap_length_const _ _ 7,flatMap_length_const _ _ 6]
  · simp only [List.length_finRange]; omega
  · intro e he; rfl
  · intro v hv; simp

#print axioms nodup_map
#print axioms nodup_flatMap
#print axioms flatMap_length_const
#print axioms allInc_mem
#print axioms allInc_nodup
#print axioms incidence_mem
#print axioms incidence_nodup
#print axioms compileDegree
#print axioms vertices_mem
#print axioms vertices_nodup
#print axioms vertex_count
#print axioms edge_mem
#print axioms edge_count
end R196Inventory

