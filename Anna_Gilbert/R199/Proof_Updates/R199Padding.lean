import GilbertCliqueCut
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Padding
open GilbertCliqueCut

structure RawInput where
  k : Nat
  u : Nat
  hk : 2 ≤ k
  col : Fin u → Fin k
  edges : Fin k × Fin k → List (Fin u × Fin u)
  colored : ∀ p e, e ∈ edges p → col e.1 = p.1 ∧ col e.2 = p.2

def RawInput.Clique (B : RawInput) : Prop :=
  ∃ x : Fin B.k → Fin B.u, ∀ i j, i < j → (x i,x j) ∈ B.edges (i,j)

theorem missing_pair_no_clique (B : RawInput) (p : Fin B.k × Fin B.k)
    (hp : p.1 < p.2) (h : B.edges p=[]) : ¬B.Clique := by
  intro ⟨x,hx⟩
  have hh := hx p.1 p.2 hp
  have he : B.edges (p.1,p.2)=[] := h
  rw [he] at hh
  simp at hh

structure Raw where
  k : Nat
  u : Nat
  hk : 2 ≤ k
  col : Fin u → Fin k
  rep : Fin k → Fin u
  rep_col : ∀ i, col (rep i) = i
  edges : Fin k × Fin k → List (Fin u × Fin u)
  colored : ∀ p e, e ∈ edges p → col e.1 = p.1 ∧ col e.2 = p.2
  nonempty : ∀ p, p.1 < p.2 → edges p ≠ []

def zeroColor (B : RawInput) : Fin B.k := ⟨0,by have := B.hk; omega⟩
def oneColor (B : RawInput) : Fin B.k := ⟨1,by have := B.hk; omega⟩

theorem zero_lt_one (B : RawInput) : zeroColor B < oneColor B := by
  change 0<1
  omega

theorem zero_lt_color (B : RawInput) (i : Fin B.k) (hi : i≠zeroColor B) :
    zeroColor B < i := by
  have hval : i.val≠0 := by
    intro hh
    apply hi
    exact Fin.ext hh
  change 0<i.val
  omega

def firstAllowed (B : RawInput) (p : Fin B.k × Fin B.k)
    (h : B.edges p ≠ []) : Fin B.u × Fin B.u :=
  (B.edges p)[0]'(List.length_pos_iff.mpr h)

theorem firstAllowed_mem (B : RawInput) (p : Fin B.k × Fin B.k) (h : B.edges p ≠ []) :
    firstAllowed B p h ∈ B.edges p := by
  exact List.getElem_mem (List.length_pos_iff.mpr h)

def representative (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) (i : Fin B.k) : Fin B.u :=
  if hi : i=zeroColor B then
    (firstAllowed B (zeroColor B,oneColor B) (h _ (zero_lt_one B))).1
  else
    (firstAllowed B (zeroColor B,i) (h _ (zero_lt_color B i hi))).2

theorem representative_color (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) (i : Fin B.k) :
    B.col (representative B h i)=i := by
  unfold representative
  split
  · rename_i hi
    exact (B.colored _ _ (firstAllowed_mem B _ _)).1.trans hi.symm
  · exact (B.colored _ _ (firstAllowed_mem B _ _)).2

theorem representatives_exist (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) (i : Fin B.k) :
    ∃ v : Fin B.u, B.col v=i :=
  ⟨representative B h i,representative_color B h i⟩

def RawInput.withRepresentatives (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) : Raw where
  k := B.k
  u := B.u
  hk := B.hk
  col := B.col
  rep := representative B h
  rep_col := representative_color B h
  edges := B.edges
  colored := B.colored
  nonempty := h

def Raw.Clique (R : Raw) : Prop :=
  ∃ x : Fin R.k → Fin R.u, ∀ i j, i < j → (x i,x j) ∈ R.edges (i,j)

def Raw.defaultEdge (R : Raw) (p : Fin R.k × Fin R.k) : Fin R.u × Fin R.u :=
  (R.rep p.1,R.rep p.2)

def Raw.firstEdge (R : Raw) (p : Fin R.k × Fin R.k) : Fin R.u × Fin R.u :=
  (R.edges p).getD 0 (R.defaultEdge p)

def Raw.paddedEdge (R : Raw) (p : Fin R.k × Fin R.k) (r : Nat) : Fin R.u × Fin R.u :=
  (R.edges p).getD (r-1) (R.firstEdge p)

theorem getD_mem_or_default {α : Type} (L : List α) (i : Nat) (d : α) :
    L.getD i d ∈ L ∨ L.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => exact Or.inr rfl
  | some a => exact Or.inl (List.mem_iff_getElem?.mpr ⟨i,h⟩)

theorem first_mem (R : Raw) (p : Fin R.k × Fin R.k) (hp : p.1 < p.2) :
    R.firstEdge p ∈ R.edges p := by
  unfold Raw.firstEdge
  rw [List.getD_eq_getElem?_getD]
  have hh : 0 < (R.edges p).length := List.length_pos_iff.mpr (R.nonempty p hp)
  rw [List.getElem?_eq_getElem hh]
  exact List.getElem_mem hh

theorem first_colored (R : Raw) (p : Fin R.k × Fin R.k) :
    R.col (R.firstEdge p).1 = p.1 ∧ R.col (R.firstEdge p).2 = p.2 := by
  unfold Raw.firstEdge
  rcases getD_mem_or_default (R.edges p) 0 (R.defaultEdge p) with h|h
  · exact R.colored p _ h
  · rw [h]
    exact ⟨R.rep_col _,R.rep_col _⟩

theorem padded_colored (R : Raw) (p : Fin R.k × Fin R.k) (r : Nat) :
    R.col (R.paddedEdge p r).1 = p.1 ∧ R.col (R.paddedEdge p r).2 = p.2 := by
  unfold Raw.paddedEdge
  rcases getD_mem_or_default (R.edges p) (r-1) (R.firstEdge p) with h|h
  · exact R.colored p _ h
  · rw [h]
    exact first_colored R p

theorem padded_mem (R : Raw) (p : Fin R.k × Fin R.k) (hp : p.1 < p.2) (r : Nat) :
    R.paddedEdge p r ∈ R.edges p := by
  unfold Raw.paddedEdge
  rcases getD_mem_or_default (R.edges p) (r-1) (R.firstEdge p) with h|h
  · exact h
  · rw [h]; exact first_mem R p hp

theorem padded_covers (R : Raw) (p : Fin R.k × Fin R.k) (e : Fin R.u × Fin R.u)
    (h : e ∈ R.edges p) (m : Nat) (hm : (R.edges p).length ≤ m) :
    ∃ r, 1≤r ∧ r≤m ∧ R.paddedEdge p r=e := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  have hi' : i < (R.edges p).length := by
    by_cases hlt : i < (R.edges p).length
    · exact hlt
    · rw [List.getElem?_eq_none (by omega)] at hi
      contradiction
  refine ⟨i+1,by omega,by omega,?_⟩
  unfold Raw.paddedEdge
  rw [show i+1-1=i by omega,List.getD_eq_getElem?_getD,hi]
  rfl

def Raw.normalize (R : Raw) (m : Nat) (hm : 1≤m) : Inst where
  k := R.k
  m := m
  u := R.u
  hk := R.hk
  hm := hm
  col := R.col
  a := fun p r => (R.paddedEdge p r).1
  b := fun p r => (R.paddedEdge p r).2
  ha := fun p r => (padded_colored R p r).1
  hb := fun p r => (padded_colored R p r).2

theorem normalize_clique_iff (R : Raw) (m : Nat) (hm : 1≤m)
    (hbound : ∀ p, p.1 < p.2 → (R.edges p).length≤m) :
    R.Clique ↔ (R.normalize m hm).Clique := by
  constructor
  · intro ⟨x,hx⟩
    refine ⟨x,fun i j hij => ?_⟩
    obtain ⟨r,hr1,hrm,he⟩ := padded_covers R (i,j) (x i,x j) (hx i j hij) m (hbound (i,j) hij)
    exact ⟨r,hr1,hrm,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · intro ⟨x,hx⟩
    change Fin R.k → Fin R.u at x
    refine ⟨x,fun i j hij => ?_⟩
    obtain ⟨r,_,_,ha,hb⟩ := hx i j hij
    have he : R.paddedEdge (i,j) r=(x i,x j) := Prod.ext ha hb
    rw [←he]
    exact padded_mem R (i,j) hij r

theorem raw_normalization (B : RawInput) (m : Nat) (hm : 1≤m)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ [])
    (hbound : ∀ p, p.1 < p.2 → (B.edges p).length≤m) :
    B.Clique ↔ ((B.withRepresentatives h).normalize m hm).Clique :=
  normalize_clique_iff (B.withRepresentatives h) m hm hbound

def RawInput.entries (B : RawInput) : List Nat :=
  (List.finRange B.k).flatMap fun i =>
    (List.finRange B.k).map fun j => (B.edges (i,j)).length

def RawInput.width (B : RawInput) : Nat := 1+B.entries.sum

theorem mem_le_sum {l : List Nat} {n : Nat} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with he|he
    · subst a; simp [List.sum_cons]
    · have hh := ih he
      simp [List.sum_cons]
      omega

theorem width_bound (B : RawInput) (p : Fin B.k × Fin B.k) :
    (B.edges p).length≤B.width := by
  have hm : (B.edges p).length ∈ B.entries := by
    unfold RawInput.entries
    exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩
  have hh := mem_le_sum hm
  unfold RawInput.width
  omega

def RawInput.padded (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) : Inst :=
  (B.withRepresentatives h).normalize B.width (by unfold RawInput.width; omega)

theorem raw_padded_iff (B : RawInput)
    (h : ∀ p, p.1 < p.2 → B.edges p ≠ []) :
    B.Clique ↔ (B.padded h).Clique :=
  raw_normalization B B.width (by unfold RawInput.width; omega) h (fun p _ => width_bound B p)

#print axioms width_bound
#print axioms raw_padded_iff
#print axioms missing_pair_no_clique
#print axioms representatives_exist
#print axioms raw_normalization
#print axioms first_mem
#print axioms padded_mem
#print axioms padded_covers
#print axioms normalize_clique_iff
end R199Padding
