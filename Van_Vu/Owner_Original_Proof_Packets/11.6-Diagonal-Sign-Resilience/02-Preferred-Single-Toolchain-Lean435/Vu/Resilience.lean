module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section

/-! Exact finite counting reductions for Vu 11.6 (not a proof of asymptotic stubbornness).
False/true encode the two signs. No distributional estimate is assumed in these lemmas. -/
namespace Vu.Resilience

abbrev SignArray (n : ℕ) := Matrix (Fin n) (Fin n) Bool

/-- Toggle precisely the entries (i,i) with i in S. -/
def switchDiag {n : ℕ} (S : Finset (Fin n)) (M : SignArray n) : SignArray n :=
  fun i j => if i = j ∧ i ∈ S then !(M i j) else M i j

@[simp] theorem switchDiag_involutive {n : ℕ} (S : Finset (Fin n)) (M : SignArray n) :
    switchDiag S (switchDiag S M) = M := by
  funext i j
  unfold switchDiag
  split_ifs <;> simp_all

/-- Arrays reachable from a bad array by toggling any subset of the editable positions T. -/
noncomputable def reachable {n : ℕ} (T : Finset (Fin n)) (bad : Finset (SignArray n)) :
    Finset (SignArray n) := by
  classical
  exact T.powerset.biUnion (fun S => bad.image (switchDiag S))

/-- Reachability is precisely the existence of a bad completion; toggling is its own inverse. -/
theorem mem_reachable_iff {n : ℕ} (T : Finset (Fin n)) (bad : Finset (SignArray n))
    (M : SignArray n) : M ∈ reachable T bad ↔
      ∃ S ⊆ T, switchDiag S M ∈ bad := by
  classical
  unfold reachable
  constructor
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨S, hS, h⟩
    rcases Finset.mem_image.mp h with ⟨B, hB, rfl⟩
    exact ⟨S, Finset.mem_powerset.mp hS, by simpa using hB⟩
  · rintro ⟨S, hS, hM⟩
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powerset.mpr hS,
      Finset.mem_image.mpr ⟨switchDiag S M, hM, switchDiag_involutive S M⟩⟩

/-- Union bound for a prespecified set of editable diagonal positions; all factors are explicit. -/
theorem card_reachable_le {n : ℕ} (T : Finset (Fin n)) (bad : Finset (SignArray n)) :
    (reachable T bad).card ≤ 2 ^ T.card * bad.card := by
  classical
  unfold reachable
  calc
    _ ≤ ∑ S ∈ T.powerset, (bad.image (switchDiag S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ T.powerset, bad.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := by simp

/-- Separate fiber-stable rare obstructions from the full-matrix exceptional set before the union
bound. Taking T of size n-t leaves the characteristic factor 2^(n-t), not 2^n. -/
theorem card_reachable_le_stable {n : ℕ} (T : Finset (Fin n))
    (bad rare exceptional : Finset (SignArray n))
    (cover : ∀ M ∈ bad, M ∈ rare ∨ M ∈ exceptional)
    (stable : ∀ S ⊆ T, ∀ M ∈ rare, switchDiag S M ∈ rare) :
    (reachable T bad).card ≤ rare.card + 2 ^ T.card * exceptional.card := by
  classical
  have hsub : reachable T bad ⊆ rare ∪ reachable T exceptional := by
    intro M h
    obtain ⟨S, hS, hbad⟩ := (mem_reachable_iff _ _ _).mp h
    rcases cover _ hbad with hr | he
    · exact Finset.mem_union_left _ (by simpa using stable S hS (switchDiag S M) hr)
    · exact Finset.mem_union_right _ ((mem_reachable_iff _ _ _).mpr ⟨S, hS, he⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (card_reachable_le T exceptional) rare.card))


/-- Flip a sign by a prescribed factor: false means +, true means −. -/
def twist (b x : Bool) : Bool := if b then !x else x

@[simp] theorem twist_twist (b x : Bool) : twist b (twist b x) = x := by
  cases b <;> cases x <;> rfl

/-- Equivalence relation of diagonal completion: all off-diagonal entries remain unchanged. -/
def IsCompletion {n : ℕ} (M N : SignArray n) : Prop :=
  ∀ i j, i ≠ j → N i j = M i j

/-- The rows agree up to a fixed sign away from both free diagonal positions. -/
def PossibleRowTwins {n : ℕ} (M : SignArray n) (i j : Fin n) (b : Bool) : Prop :=
  ∀ k, k ≠ i → k ≠ j → M i k = twist b (M j k)

def completeRowTwins {n : ℕ} (M : SignArray n) (i j : Fin n) (b : Bool) : SignArray n :=
  fun r c => if r = i ∧ c = i then twist b (M j i)
    else if r = j ∧ c = j then twist b (M i j) else M r c

theorem completeRowTwins_unchanged {n : ℕ} (M : SignArray n) (i j : Fin n) (b : Bool) :
    IsCompletion M (completeRowTwins M i j b) := by
  intro r c hrc
  have hi : ¬(r = i ∧ c = i) := fun h => hrc (h.1.trans h.2.symm)
  have hj : ¬(r = j ∧ c = j) := fun h => hrc (h.1.trans h.2.symm)
  simp [completeRowTwins, hi, hj]

/-- Exact criterion for a pair of rows to become identical/opposite after diagonal edits. -/
theorem exists_twin_completion_iff {n : ℕ} (M : SignArray n) (i j : Fin n)
    (hij : i ≠ j) (b : Bool) :
    (∃ N, IsCompletion M N ∧ ∀ k, N i k = twist b (N j k)) ↔
      PossibleRowTwins M i j b := by
  constructor
  · rintro ⟨N, hN, hpair⟩ k hki hkj
    simpa only [hN i k hki.symm, hN j k hkj.symm] using hpair k
  · intro h
    refine ⟨completeRowTwins M i j b, completeRowTwins_unchanged M i j b, ?_⟩
    intro k
    by_cases hki : k = i
    · subst k
      simp [completeRowTwins, hij, hij.symm]
    by_cases hkj : k = j
    · subst k
      simp [completeRowTwins, hij, hij.symm]
    · simpa [completeRowTwins, hij, hij.symm, hki, hkj] using h k hki hkj

theorem switchDiag_completion {n : ℕ} (M : SignArray n) (S : Finset (Fin n)) :
    IsCompletion M (switchDiag S M) := by
  intro i j hij
  simp [switchDiag, hij]

/-- The twin obstruction depends only on off-diagonal entries, so it is the stable part
one may remove before applying the power-of-two union bound. -/
theorem possibleRowTwins_completion_iff {n : ℕ} {M N : SignArray n}
    (hc : IsCompletion M N) (i j : Fin n) (b : Bool) :
    PossibleRowTwins M i j b ↔ PossibleRowTwins N i j b := by
  constructor
  · intro h k hki hkj
    simpa only [hc i k hki.symm, hc j k hkj.symm] using h k hki hkj
  · intro h k hki hkj
    simpa only [hc i k hki.symm, hc j k hkj.symm] using h k hki hkj

#print axioms Vu.Resilience.card_reachable_le_stable
#print axioms Vu.Resilience.exists_twin_completion_iff

/-- All bits in the other n−1 rows and two remaining bits of the designated row are free. -/
abbrev TwinData {n : ℕ} (i : Fin n) :=
  ({r : Fin n // r ≠ i} → Fin n → Bool) × Bool × Bool

def decodeTwin {n : ℕ} (i j : Fin n) (hij : i ≠ j) (b : Bool)
    (x : TwinData i) : SignArray n :=
  fun r c => if hr : r = i then
    if c = i then x.2.1 else if c = j then x.2.2 else twist b (x.1 ⟨j,hij.symm⟩ c)
  else x.1 ⟨r,hr⟩ c

def twinDataEquiv {n : ℕ} (i j : Fin n) (hij : i ≠ j) (b : Bool) :
    {M : SignArray n // PossibleRowTwins M i j b} ≃ TwinData i where
  toFun M := (fun r c => M.1 r.1 c, M.1 i i, M.1 i j)
  invFun x := ⟨decodeTwin i j hij b x, by
    intro k hki hkj
    simp [decodeTwin, hki, hkj, hij.symm]⟩
  left_inv M := by
    apply Subtype.ext
    funext r c
    by_cases hr : r = i
    · subst r
      by_cases hci : c = i
      · simp [decodeTwin, hci]
      by_cases hcj : c = j
      · simp [decodeTwin, hci, hcj, hij, hij.symm]
      · simpa [decodeTwin, hci, hcj] using (M.2 c hci hcj).symm
    · simp [decodeTwin, hr]
  right_inv x := by
    obtain ⟨f, x, y⟩ := x
    apply Prod.ext
    · funext r c
      simp [decodeTwin, r.2]
    · simp [decodeTwin, hij, hij.symm]

/-- Exact number of sign arrays for which one fixed signed pair can be made equal. Since
there are 2^(n*n) arrays, the uniform probability is 2^(−(n−2)). -/
theorem card_possibleRowTwins {n : ℕ} (i j : Fin n) (hij : i ≠ j) (b : Bool) :
    Nat.card {M : SignArray n // PossibleRowTwins M i j b} =
      2 ^ (n * (n - 1)) * 4 := by
  classical
  rw [Nat.card_congr (twinDataEquiv i j hij b)]
  have hs : Fintype.card {r : Fin n // r ≠ i} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  simp [TwinData, Nat.card_eq_fintype_card, hs, ← Nat.pow_mul]
#print axioms Vu.Resilience.card_possibleRowTwins

end Vu.Resilience
