import Q5Signed
namespace GilbertQ5Truncated
open GilbertQ2Repair GilbertQ5Signed
set_option autoImplicit false

/- The true violating cycle cannot be removed by either truncation.
In the unmarked case, rest ≥ 0 consists of the other unmarked edges.
In the marked case the complement total dominates its maximum edge. -/
theorem unmarked_filter_safe (F rest mark M U : Int)
    (hr : 0≤rest) (hneg : F+rest-mark<0)
    (hh : mark≤M) (hU : M≤U) : F<U := by omega

theorem marked_filter_safe (c Q M L : Int)
    (hneg : c+Q<0) (hM : M≤Q) (hL : L≤M) : c< -L := by omega

theorem smaller_cost_retained (v actual bound : Int)
    (h : v≤actual) (ha : actual<bound) : v<bound := by omega

/- Fix an extremal complementary system. The unmarked total becomes
an affine image of the entire signed-deficit alphabet. -/
def unmarkedAlphabet (deficits : List Int) (U Q : Int) : List Int :=
  deficits.map (fun d => 2*U-Q-d)

theorem unmarkedAlphabet_length (deficits : List Int) (U Q : Int) :
    (unmarkedAlphabet deficits U Q).length=deficits.length := by simp [unmarkedAlphabet]

theorem unmarkedAlphabet_mem (deficits : List Int) (U Q W Fmax d : Int)
    (hFM : Fmax≤W) (hfilter : W<U) (hd : d∈deficits)
    (hdeficit : d=2*max Fmax U-(W+Q)) :
    W∈unmarkedAlphabet deficits U Q := by
  simp only [unmarkedAlphabet,List.mem_map]
  exact ⟨d,hd,by omega⟩

/- For marked systems, strict negativity ensures the mark exceeds
every edge in the prefix; its magnitude exceeds the minimum
complement maximum. Consequently the mark cancels from the
affine image and the alphabet has precisely the deficit-list size. -/
def markedAlphabet (deficits : List Int) (Q : Int) : List Int :=
  deficits.map (fun d => -Q-d)

theorem markedAlphabet_length (deficits : List Int) (Q : Int) :
    (markedAlphabet deficits Q).length=deficits.length := by simp [markedAlphabet]

theorem marked_largest (h W c Fmax L : Int)
    (hrest : h≤W) (hL : 0≤L) (hfilter : c< -L) (hc : c=W-2*h)
    (hlo : h≤Fmax) (hhi : Fmax≤max h (W-h)) :
    h>L ∧ Fmax=h := by omega

theorem markedAlphabet_mem (deficits : List Int) (Q L W h Fmax c d : Int)
    (hrest : h≤W) (hL : 0≤L) (hfilter : c< -L) (hc : c=W-2*h)
    (hlo : h≤Fmax) (hhi : Fmax≤max h (W-h))
    (hd : d∈deficits) (hdeficit : d=2*max Fmax L-(W+Q)) :
    c∈markedAlphabet deficits Q := by
  have hmax := marked_largest h W c Fmax L hrest hL hfilter hc hlo hhi
  simp only [markedAlphabet,List.mem_map]
  exact ⟨d,hd,by omega⟩

/- The complement DP uses min/max of the maximum edge weight.
Compatible patterns allow independent choices, so extrema commute
with max on the two components. -/
def MaxWitness (x : Int) (xs : List Int) : Prop :=
  x∈xs ∧ ∀ y, y∈xs → y≤x

def maxCosts (xs ys : List Int) : List Int :=
  xs.flatMap (fun x => ys.map (fun y => max x y))

theorem minmax_exact (xs ys : List Int) (x y : Int)
    (hx : MinWitness x xs) (hy : MinWitness y ys) :
    MinWitness (max x y) (maxCosts xs ys) := by
  unfold MinWitness at *
  unfold maxCosts
  constructor
  · simp only [List.mem_flatMap,List.mem_map]
    exact ⟨x,hx.1,y,hy.1,rfl⟩
  · intro z hz
    simp only [List.mem_flatMap,List.mem_map] at hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    have a := hx.2 u hu
    have b := hy.2 v hv
    omega

theorem maxmax_exact (xs ys : List Int) (x y : Int)
    (hx : MaxWitness x xs) (hy : MaxWitness y ys) :
    MaxWitness (max x y) (maxCosts xs ys) := by
  unfold MaxWitness at *
  unfold maxCosts
  constructor
  · simp only [List.mem_flatMap,List.mem_map]
    exact ⟨x,hx.1,y,hy.1,rfl⟩
  · intro z hz
    simp only [List.mem_flatMap,List.mem_map] at hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    have a := hx.2 u hu
    have b := hy.2 v hv
    omega

/- A coordinate-specific alphabet bound for tuples of actual profile
values. Coordinate alphabets can differ by their fixed complement
weights, but all have size at most K+1. -/
def profilesOf {α : Type} : List (List α)→List (List α)
  | [] => [[]]
  | a::t => a.flatMap (fun x => (profilesOf t).map (fun p => x::p))

theorem profilesOf_length {α : Type} (alphabets : List (List α)) (K : Nat)
    (h : ∀ a, a∈alphabets → a.length≤K) :
    (profilesOf alphabets).length≤K^alphabets.length := by
  induction alphabets with
  | nil => simp [profilesOf]
  | cons a t ih =>
    have h1 : a.length≤K := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    unfold profilesOf
    rw [flatMap_const_len _ _ (profilesOf t).length (fun _ _ => by simp)]
    simp only [List.length_cons,Nat.pow_succ]
    have hm := Nat.mul_le_mul h1 h2
    simpa [Nat.mul_comm] using hm

def coordinateMembership {α : Type} : List α → List (List α)→Prop
  | [], [] => True
  | a::t, b::u => a∈b ∧ coordinateMembership t u
  | _, _ => False

theorem profilesOf_mem {α : Type} (p : List α) (A : List (List α))
    (h : coordinateMembership p A) : p∈profilesOf A := by
  induction p generalizing A with
  | nil =>
    cases A with
    | nil => simp [profilesOf]
    | cons a t => simp [coordinateMembership] at h
  | cons x p ih =>
    cases A with
    | nil => simp [coordinateMembership] at h
    | cons a t =>
      have hm : x∈a ∧ coordinateMembership p t := h
      have ht := ih t hm.2
      simp only [profilesOf,List.mem_flatMap,List.mem_map]
      exact ⟨x,hm.1,p,ht,rfl⟩

theorem truncated_profile_count {α : Type} [BEq α] [LawfulBEq α]
    (profiles : List (List α)) (A : List (List α)) (K : Nat)
    (hn : profiles.Nodup)
    (h : ∀ p, p∈profiles → coordinateMembership p A)
    (hA : ∀ a, a∈A → a.length≤K+1) :
    profiles.length≤(K+1)^A.length := by
  have hsub : ∀ p, p∈profiles → p∈profilesOf A := fun p hp => profilesOf_mem p A (h p hp)
  exact Nat.le_trans (nodup_subset_length profiles (profilesOf A) hn hsub)
    (profilesOf_length A (K+1) hA)

/- The universal polynomial-time timeout corollary: if the
FPT runtime bound exceeds the chosen N^(c+1) timeout, the factor
parameter F alone bounds the cost of the trivial repair. -/
theorem timeout_implies_large_factor (N F P : Nat)
    (_hP : 0<P) (h : N*P<F*P) : N<F := by
  by_cases hn : N<F
  · exact hn
  · have hle : F≤N := by omega
    have hm := Nat.mul_le_mul_right P hle
    omega

theorem timeout_approx_ratio (N F P cost opt : Nat)
    (hP : 0<P) (h : N*P<F*P) (hc : cost≤N) (ho : 1≤opt) :
    cost≤F*opt := by
  have hf := timeout_implies_large_factor N F P hP h
  have hm := Nat.mul_le_mul_left F ho
  simp at hm
  omega

#print axioms unmarked_filter_safe
#print axioms marked_filter_safe
#print axioms smaller_cost_retained
#print axioms unmarkedAlphabet_mem
#print axioms markedAlphabet_mem
#print axioms minmax_exact
#print axioms maxmax_exact
#print axioms truncated_profile_count
#print axioms timeout_approx_ratio
end GilbertQ5Truncated
