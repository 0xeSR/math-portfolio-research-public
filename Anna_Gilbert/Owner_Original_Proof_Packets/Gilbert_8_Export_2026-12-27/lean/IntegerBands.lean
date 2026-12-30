import IntervalProgram

/-! Executable integer intervals for the treewidth-two algorithm.
The proof transfers all operations to closed subsets of the reals. -/
namespace Gilbert.IntegerBands
open Gilbert.IntervalExistence Gilbert.MergeIntervals Gilbert.EndpointSize Gilbert.IntervalCharge
open scoped Classical

structure Bin where
  lo : ℤ
  hi : ℤ
  ray : Bool
  pos : 0 ≤ lo
  deriving Repr, DecidableEq

noncomputable def band (i : Bin) : Band :=
  ⟨i.lo,i.hi,i.ray = true,by exact_mod_cast i.pos⟩

def valid (i : Bin) := i.ray || decide (i.lo ≤ i.hi)
def cross (i j : Bin) :=
  (i.ray || decide (j.lo ≤ i.hi)) && (j.ray || decide (i.lo ≤ j.hi))

def unionBin (i j : Bin) : Bin :=
  ⟨min i.lo j.lo,max i.hi j.hi,i.ray || j.ray,le_min i.pos j.pos⟩
def both (i j : Bin) : Bin :=
  ⟨max i.lo j.lo,if i.ray then j.hi else if j.ray then i.hi else min i.hi j.hi,
    i.ray && j.ray,i.pos.trans (le_max_left _ _)⟩
def joinBin (i j : Bin) : Bin :=
  ⟨max 0 (max (if j.ray then 0 else i.lo-j.hi) (if i.ray then 0 else j.lo-i.hi)),
    i.hi+j.hi,i.ray || j.ray,le_max_left _ _⟩

lemma valid_iff (i : Bin) : valid i = true ↔ Good (band i) := by
  simp [valid,Good,band]

lemma cross_iff {i j : Bin} (a : Good (band i)) (b : Good (band j)) :
    cross i j = true ↔ Cross (band i) (band j) := by
  rw [check _ _ a b]
  simp [cross,band]

lemma union_spec (i j : Bin) : band (unionBin i j) = hull (band i) (band j) := by
  simp [band,unionBin,hull]

lemma both_spec (i j : Bin) : band (both i j) = meet (band i) (band j) := by
  cases a : i.ray <;> cases b : j.ray <;> simp [band,both,meet,a,b]

lemma join_spec (i j : Bin) : band (joinBin i j) = star (band i) (band j) := by
  cases a : i.ray <;> cases b : j.ray <;> simp [band,joinBin,IntervalExistence.star,a,b]

abbrev Row := List Bin
def Contains (L : Row) (x : ℝ) := ∃ i ∈ L, Mem (band i) x
def SortedOut (L : Row) :=
  (∀ i ∈ L, Good (band i)) ∧ L.Pairwise (fun i j => ¬Cross (band i) (band j))

def put (i : Bin) : Row → Row
  | [] => [i]
  | j::t => if cross i j then put (unionBin i j) t else j :: put i t

def tidy : Row → Row
  | [] => []
  | i::t => if valid i then put i (tidy t) else tidy t

lemma cons (i : Bin) (t : Row) (x : ℝ) :
    Contains (i::t) x ↔ Mem (band i) x ∨ Contains t x := by
  simp [Contains]

lemma normal_cons (i : Bin) (t : Row) :
    SortedOut (i::t) ↔ Good (band i) ∧ (∀ j ∈ t, ¬Cross (band i) (band j)) ∧ SortedOut t := by
  simp only [SortedOut,List.forall_mem_cons,List.pairwise_cons]; tauto

lemma put_ok (i : Bin) (t : Row) (gi : Good (band i)) (g : SortedOut t) :
    SortedOut (put i t) ∧ (∀ x, Contains (put i t) x ↔ Mem (band i) x ∨ Contains t x) := by
  induction t generalizing i with
  | nil => simp [put,SortedOut,gi,Contains]
  | cons j t ih =>
    obtain ⟨gj,d,h⟩ := (normal_cons j t).mp g
    rw [put]
    split
    · rename_i yes
      have c := (cross_iff gi gj).mp yes
      have m (x : ℝ) : Mem (band (unionBin i j)) x ↔ Mem (band i) x ∨ Mem (band j) x := by
        rw [union_spec,union_iff c]
      obtain ⟨u,v⟩ := ih (unionBin i j) (good_of_mem ((m _).mpr (.inl (left_mem gi)))) h
      exact ⟨u,fun x => by rw [v,m,cons,or_assoc]⟩
    · rename_i no
      obtain ⟨u,v⟩ := ih i gi h
      refine ⟨(normal_cons _ _).mpr ⟨gj,?_,u⟩,fun x => by rw [cons,v,cons,or_left_comm]⟩
      rintro k l ⟨x,a,b⟩
      rcases (v x).mp ⟨k,l,b⟩ with e|⟨y,r,s⟩
      · exact no ((cross_iff gi gj).mpr ⟨x,e,a⟩)
      · exact d y r ⟨x,a,s⟩

theorem tidy_ok (t : Row) :
    SortedOut (tidy t) ∧ ∀ x, Contains (tidy t) x ↔ Contains t x := by
  induction t with
  | nil => simp [tidy,SortedOut]
  | cons i t ih =>
    rw [tidy]
    split
    · rename_i yes
      obtain ⟨u,v⟩ := put_ok i _ ((valid_iff i).mp yes) ih.1
      exact ⟨u,fun x => by rw [v,ih.2,cons]⟩
    · rename_i no
      refine ⟨ih.1,?_⟩
      intro x
      rw [ih.2,cons]
      exact (or_iff_right (fun h => no ((valid_iff i).mpr (good_of_mem h)))).symm

end Gilbert.IntegerBands
#print axioms Gilbert.IntegerBands.tidy_ok
