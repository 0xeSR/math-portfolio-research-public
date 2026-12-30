import Q2Principal
namespace GilbertQ5Signed
open GilbertQ2Repair
set_option autoImplicit false

/- Diamond K4 minus its terminal edge. a,b,c,d are the four
terminal-to-interior path lengths and e is the middle path. -/
def diamondLengths (a b c d e : Int) : List Int :=
  [a+b,c+d,a+e+d,c+e+b]

theorem diamond_unequal (a b c d e : Int) (he : 0<e) :
    ∃ x y, x∈diamondLengths a b c d e ∧ y∈diamondLengths a b c d e ∧ x<y := by
  by_cases h1 : a+b=c+d
  · by_cases h2 : a+b=a+e+d
    · have h3 : a+b≠c+e+b := by omega
      rcases Int.lt_or_gt_of_ne h3 with h|h
      · exact ⟨a+b,c+e+b,by simp [diamondLengths],by simp [diamondLengths],h⟩
      · exact ⟨c+e+b,a+b,by simp [diamondLengths],by simp [diamondLengths],h⟩
    · rcases Int.lt_or_gt_of_ne h2 with h|h
      · exact ⟨a+b,a+e+d,by simp [diamondLengths],by simp [diamondLengths],h⟩
      · exact ⟨a+e+d,a+b,by simp [diamondLengths],by simp [diamondLengths],h⟩
  · rcases Int.lt_or_gt_of_ne h1 with h|h
    · exact ⟨a+b,c+d,by simp [diamondLengths],by simp [diamondLengths],h⟩
    · exact ⟨c+d,a+b,by simp [diamondLengths],by simp [diamondLengths],h⟩

/- Successively changing one diamond from a shorter to a longer
terminal path produces distinct strictly decreasing signed excesses.
This holds for arbitrary finite lists of positive gains. -/
def descending (start : Int) : List Int → List Int
  | [] => [start]
  | h::t => start :: descending (start-h) t

theorem descending_length (start : Int) (gains : List Int) :
    (descending start gains).length=gains.length+1 := by
  induction gains generalizing start with
  | nil => simp [descending]
  | cons h t ih => simp [descending,ih]

theorem descending_max (start : Int) (gains : List Int)
    (hp : ∀ x, x∈gains → 0<x) :
    ∀ v, v∈descending start gains → v≤start := by
  induction gains generalizing start with
  | nil =>
    intro v hv
    simp [descending] at hv
    omega
  | cons h t ih =>
    intro v hv
    simp only [descending,List.mem_cons] at hv
    rcases hv with hv|hv
    · omega
    · have hpos := hp h (by simp)
      have hh := ih (start-h) (fun x hx => hp x (by simp [hx])) v hv
      omega

theorem descending_nodup (start : Int) (gains : List Int)
    (hp : ∀ x, x∈gains → 0<x) :
    (descending start gains).Nodup := by
  induction gains generalizing start with
  | nil => simp [descending]
  | cons h t ih =>
    have hp' : ∀ x, x∈t → 0<x := fun x hx => hp x (by simp [hx])
    have hpos := hp h (by simp)
    simp only [descending,List.nodup_cons]
    constructor
    · intro hm
      have hle := descending_max (start-h) t hp' start hm
      omega
    · exact ih (start-h) hp'

/- Signed-excess alphabet: under any fixed complementary completion of
weight q, every partial total weight is in this explicit finite list. -/
def possibleTotals (weights deficits : List Int) (q : Int) : List Int :=
  weights.flatMap (fun m => deficits.map (fun d => 2*m-q-d))

theorem possibleTotals_length (weights deficits : List Int) (q : Int) :
    (possibleTotals weights deficits q).length=weights.length*deficits.length := by
  unfold possibleTotals
  apply flatMap_const_len
  intro x _
  simp

theorem possibleTotals_mem (weights deficits : List Int) (q m d w : Int)
    (hm : m∈weights) (hd : d∈deficits)
    (eq : d=2*m-(w+q)) :
    w∈possibleTotals weights deficits q := by
  simp only [possibleTotals,List.mem_flatMap,List.mem_map]
  exact ⟨m,hm,d,hd,by omega⟩

def possibleMarked (weights totals : List Int) : List Int :=
  weights.flatMap (fun h => totals.map (fun s => s-2*h))

theorem possibleMarked_length (weights totals : List Int) :
    (possibleMarked weights totals).length=weights.length*totals.length := by
  unfold possibleMarked
  apply flatMap_const_len
  intro x _
  simp

theorem possibleMarked_mem (weights totals : List Int) (h s : Int)
    (hh : h∈weights) (hs : s∈totals) :
    s-2*h∈possibleMarked weights totals := by
  simp only [possibleMarked,List.mem_flatMap,List.mem_map]
  exact ⟨h,hh,s,hs,rfl⟩

theorem marked_alphabet_bound (weights deficits : List Int) (q : Int) :
    (possibleMarked weights (possibleTotals weights deficits q)).length
      =weights.length*weights.length*deficits.length := by
  rw [possibleMarked_length,possibleTotals_length,Nat.mul_assoc]

/- Numerical Bellman gluing. If two combinatorial patterns are
compatible, *every* pair of their witnessing systems is compatible,
so the minimum total signed cost is the sum of attained minima. -/
def MinWitness (x : Int) (xs : List Int) : Prop :=
  x∈xs ∧ ∀ y, y∈xs → x≤y

def sumCosts (xs ys : List Int) : List Int :=
  xs.flatMap (fun x => ys.map (fun y => x+y))

theorem minplus_exact (xs ys : List Int) (x y : Int)
    (hx : MinWitness x xs) (hy : MinWitness y ys) :
    MinWitness (x+y) (sumCosts xs ys) := by
  unfold MinWitness at *
  unfold sumCosts
  constructor
  · simp only [List.mem_flatMap,List.mem_map]
    exact ⟨x,hx.1,y,hy.1,rfl⟩
  · intro z hz
    simp only [List.mem_flatMap,List.mem_map] at hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    have h1 := hx.2 u hu
    have h2 := hy.2 v hv
    omega

theorem negative_mark_is_heavy (mark rest : Int) :
    (mark+rest)-2*mark<0 ↔ rest<mark := by omega

/- A finite-state profile search bound independent of numerical
weight magnitudes. Every coordinate takes a value from an alphabet
of case-dependent size; here a common alphabet is sufficient. -/
theorem finite_profile_count {α : Type} [BEq α] [LawfulBEq α]
    (alphabet : List α) (width : Nat) (profiles : List (List α))
    (hn : profiles.Nodup)
    (h : ∀ p, p∈profiles → p.length=width ∧ ∀ x, x∈p → x∈alphabet) :
    profiles.length≤alphabet.length^width := by
  have hsub : ∀ p, p∈profiles → p∈enumWords alphabet width := by
    intro p hp
    exact enumWords_mem alphabet p width (h p hp).1 (h p hp).2
  have hlen := nodup_subset_length profiles (enumWords alphabet width) hn hsub
  simpa only [enumWords_length] using hlen

#print axioms diamond_unequal
#print axioms descending_nodup
#print axioms possibleTotals_mem
#print axioms marked_alphabet_bound
#print axioms minplus_exact
#print axioms negative_mark_is_heavy
#print axioms finite_profile_count
end GilbertQ5Signed
