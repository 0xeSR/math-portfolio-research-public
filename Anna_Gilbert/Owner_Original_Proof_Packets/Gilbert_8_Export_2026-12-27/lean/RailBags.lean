import RailGraph
/-! A path of bags of size four with pendant triangles, or a path
of bags of size five by moving each middle vertex to its parent. -/
namespace Gilbert.RailBags
open Finset Gilbert.RailGraph Gilbert.RailGraph.V
variable {n : ℕ}

def label : V n → ℕ
  | s | t => 0
  | pre i true => 4*i.val+1
  | pre i false => 4*i.val+2
  | post i true => 4*i.val+3
  | post i false => 4*i.val+4
  | mid i true => 4*i.val+1
  | mid i false => 4*i.val+2

def core : V n → Prop
  | mid _ _ | t => False
  | _ => True

def middle : V n → Prop
  | mid _ _ => True
  | _ => False

open scoped Classical
noncomputable section
def run (n j : ℕ) := univ.filter fun u : V n => core u ∧ j ≤ label u ∧ label u ≤ j+2
def spine (n j : ℕ) := insert t (run n j)
def extra (n j : ℕ) := univ.filter fun u : V n => middle u ∧ label u = j
def path (n j : ℕ) := spine n j ∪ extra n j
def leaf (i : Idx n) (b : Bool) : Finset (V n) := {pre i b,mid i b,post i b}

lemma unique {u v : V n} (h : (core u ∧ core v) ∨ (middle u ∧ middle v))
    (e : label u = label v) : u = v := by
  cases u <;> cases v <;> simp [core,middle] at h
  all_goals
    try casesm* Bool
    all_goals simp [label] at e ⊢ <;> omega

lemma spine_size (n j : ℕ) : (spine n j).card ≤ 4 := by
  have h : Set.InjOn label (run n j : Set (V n)) := by
    intro u a v b e
    exact unique (Or.inl ⟨(mem_filter.mp a).2.1,(mem_filter.mp b).2.1⟩) e
  have sub : (run n j).image label ⊆ Icc j (j+2) := by
    intro y m
    obtain ⟨u,a,rfl⟩ := mem_image.mp m
    exact mem_Icc.mpr (mem_filter.mp a).2.2
  have k := card_le_card sub
  rw [card_image_of_injOn h,Nat.card_Icc] at k
  exact (card_insert_le _ _).trans (by omega)

lemma path_size (n j : ℕ) : (path n j).card ≤ 5 := by
  have h : (extra n j).card ≤ 1 := by
    apply card_le_one.mpr
    intro u a v b
    obtain ⟨hu,eu⟩ := (mem_filter.mp a).2
    obtain ⟨hv,ev⟩ := (mem_filter.mp b).2
    exact unique (Or.inr ⟨hu,hv⟩) (eu.trans ev.symm)
  exact (card_union_le _ _).trans (Nat.add_le_add (spine_size _ _) h)

lemma backbone {i j k : ℕ} (a : i ≤ j) (b : j ≤ k) {u : V n}
    (l : u ∈ spine n i) (r : u ∈ spine n k) : u ∈ spine n j := by
  simp only [spine,run,mem_insert,mem_filter,mem_univ,true_and] at *
  rcases l with e|⟨p,_,q⟩
  · exact Or.inl e
  rcases r with e|⟨_,z,_⟩
  · exact Or.inl e
  exact Or.inr ⟨p,b.trans z,by omega⟩

lemma interval {i j k : ℕ} (a : i ≤ j) (b : j ≤ k) {u : V n}
    (l : u ∈ path n i) (r : u ∈ path n k) : u ∈ path n j := by
  have sep (g h : ℕ) (p : u ∈ spine n g) (q : u ∈ extra n h) : False := by
    cases u <;> simp [spine,run,core,extra,middle] at p q
  rcases mem_union.mp l with m|m <;> rcases mem_union.mp r with z|z
  · exact mem_union_left _ (backbone a b m z)
  · exact (sep _ _ m z).elim
  · exact (sep _ _ z m).elim
  · have e := (mem_filter.mp m).2.2
    have f := (mem_filter.mp z).2.2
    rwa [show j = i by omega]

end
end Gilbert.RailBags
#print axioms Gilbert.RailBags.path_size
