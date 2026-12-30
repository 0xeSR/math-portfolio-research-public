module

public import Vu.StubbornProjectionExistence
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-! Exact storage and balanced recursion for interpolation-array counts.
The density penalty is stored as w = 3u, avoiding real exponents:
2^(3p) ≤ 2^w * |good inputs|^3. A compression with h retained
output rows reduces w by 2h. The CompressionScheme hypotheses are
the separate linear-algebra/packing/fiber-compression bridge. -/
namespace Vu.StubbornInterpolationCount

open Module Finset
open scoped BigOperators
noncomputable section

variable {r p m w : ℕ}

structure RowState (r p : ℕ) where
  space : Submodule ℝ (Fin r → ℝ)
  rank_le : Module.finrank ℝ space ≤ p
  rowMap : (Fin r → ℝ) →ₗ[ℝ] (Fin p → ℝ)
  rowEmbed : (Fin p → ℝ) →ₗ[ℝ] (Fin r → ℝ)
  rowEmbed_range : LinearMap.range rowEmbed = space
  rowMap_embed : rowMap.comp rowEmbed = LinearMap.id

theorem RowState.rowEmbed_apply_rowMap (st : RowState r p) (a : Fin r → ℝ)
    (ha : a ∈ st.space) : st.rowEmbed (st.rowMap a) = a := by
  rw [← st.rowEmbed_range] at ha
  obtain ⟨b, rfl⟩ := ha
  have hb : st.rowMap (st.rowEmbed b) = b :=
    LinearMap.congr_fun st.rowMap_embed b
  rw [hb]

def signVectors (n : ℕ) : Finset (Fin n → ℝ) :=
  Fintype.piFinset (fun _ => ({-1, 1} : Finset ℝ))

theorem mem_signVectors {n : ℕ} (v : Fin n → ℝ) :
    v ∈ signVectors n ↔ ∀ i, v i = -1 ∨ v i = 1 := by
  classical
  simp [signVectors, Fintype.mem_piFinset]

def rowAlphabet (st : RowState r p) : Finset (Fin r → ℝ) := by
  classical
  exact (signVectors r).filter (fun a => a ∈ st.space)

theorem mem_rowAlphabet (st : RowState r p) (a : Fin r → ℝ) :
    a ∈ rowAlphabet st ↔ a ∈ signVectors r ∧ a ∈ st.space := by
  classical
  simp [rowAlphabet]

theorem rowAlphabet_card_le (st : RowState r p) :
    (rowAlphabet st).card ≤ 2^p := by
  have h := Vu.StubbornProjectionExistence.card_sign_cube_intersection_le
    st.space (rowAlphabet st)
    (fun a ha => ((mem_rowAlphabet st a).mp ha).2)
    (fun a ha => (mem_signVectors a).mp ((mem_rowAlphabet st a).mp ha).1)
  exact h.trans (Nat.pow_le_pow_right (by decide) st.rank_le)

def rowArrays (st : RowState r p) (m : ℕ) : Finset (Fin m → Fin r → ℝ) :=
  Fintype.piFinset (fun _ => rowAlphabet st)

theorem mem_rowArrays (st : RowState r p) (A : Fin m → Fin r → ℝ) :
    A ∈ rowArrays st m ↔ ∀ i, A i ∈ rowAlphabet st :=
  Fintype.mem_piFinset

def isSignOutput (st : RowState r p) (a : Fin r → ℝ) (x : Fin p → ℝ) : Prop :=
  (∑ j, st.rowMap a j * x j) = -1 ∨ (∑ j, st.rowMap a j * x j) = 1

def goodInputs (st : RowState r p) (A : Fin m → Fin r → ℝ) : Finset (Fin p → ℝ) := by
  classical
  exact (signVectors p).filter (fun x => ∀ i, isSignOutput st (A i) x)

theorem mem_goodInputs (st : RowState r p) (A : Fin m → Fin r → ℝ) (x : Fin p → ℝ) :
    x ∈ goodInputs st A ↔ x ∈ signVectors p ∧ ∀ i, isSignOutput st (A i) x := by
  classical
  simp [goodInputs]

def validArrays (st : RowState r p) (m w : ℕ) : Finset (Fin m → Fin r → ℝ) := by
  classical
  exact (rowArrays st m).filter (fun A => 2^(3*p) ≤ 2^w * (goodInputs st A).card^3)

theorem mem_validArrays (st : RowState r p) (A : Fin m → Fin r → ℝ) (w : ℕ) :
    A ∈ validArrays st m w ↔
      (∀ i, A i ∈ rowAlphabet st) ∧ 2^(3*p) ≤ 2^w * (goodInputs st A).card^3 := by
  classical
  simp [validArrays, mem_rowArrays]

def count (st : RowState r p) (m w : ℕ) : ℕ := (validArrays st m w).card

theorem count_trivial (st : RowState r p) (m w : ℕ) :
    count st m w ≤ 2^(p*m) := by
  classical
  calc
    count st m w ≤ (rowArrays st m).card := Finset.card_filter_le ..
    _ = (rowAlphabet st).card^m := Fintype.card_piFinset_const _ _
    _ ≤ (2^p)^m := Nat.pow_le_pow_left (rowAlphabet_card_le st) _
    _ = 2^(p*m) := (pow_mul ..).symm

def leftArray {a b : ℕ} (A : Fin (a+b) → Fin r → ℝ) : Fin a → Fin r → ℝ :=
  fun i => A (Fin.castAdd b i)
def rightArray {a b : ℕ} (A : Fin (a+b) → Fin r → ℝ) : Fin b → Fin r → ℝ :=
  fun j => A (Fin.natAdd a j)

theorem goodInputs_left_superset (st : RowState r p) {a b : ℕ}
    (A : Fin (a+b) → Fin r → ℝ) :
    goodInputs st A ⊆ goodInputs st (leftArray A) := by
  intro x hx
  obtain ⟨hs, h⟩ := (mem_goodInputs st A x).mp hx
  exact (mem_goodInputs st (leftArray A) x).mpr ⟨hs, fun i => h (Fin.castAdd b i)⟩

theorem goodInputs_right_superset (st : RowState r p) {a b : ℕ}
    (A : Fin (a+b) → Fin r → ℝ) :
    goodInputs st A ⊆ goodInputs st (rightArray A) := by
  intro x hx
  obtain ⟨hs, h⟩ := (mem_goodInputs st A x).mp hx
  exact (mem_goodInputs st (rightArray A) x).mpr ⟨hs, fun i => h (Fin.natAdd a i)⟩

/-- Balanced split (indeed any disjoint split) preserves density in each
part and gives an injective encoding by the two projected row arrays. -/
theorem count_split (st : RowState r p) (a b w : ℕ) :
    count st (a+b) w ≤ count st a w * count st b w := by
  classical
  let f : (Fin (a+b) → Fin r → ℝ) → (Fin a → Fin r → ℝ) × (Fin b → Fin r → ℝ) :=
    fun A => (leftArray A, rightArray A)
  have hf : ∀ A ∈ validArrays st (a+b) w,
      f A ∈ (validArrays st a w).product (validArrays st b w) := by
    intro A hA
    obtain ⟨hRows,hDense⟩ := (mem_validArrays st A w).mp hA
    apply Finset.mem_product.mpr
    constructor
    · apply (mem_validArrays st (leftArray A) w).mpr
      refine ⟨(fun i => hRows (Fin.castAdd b i)), ?_⟩
      exact hDense.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Finset.card_le_card (goodInputs_left_superset st A)) _))
    · apply (mem_validArrays st (rightArray A) w).mpr
      refine ⟨(fun i => hRows (Fin.natAdd a i)), ?_⟩
      exact hDense.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Finset.card_le_card (goodInputs_right_superset st A)) _))
  have hinj : Function.Injective f := by
    intro A B h
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun hl j
    · exact congrFun hr j
  exact (Finset.card_le_card_of_injOn f hf hinj.injOn).trans_eq (Finset.card_product ..)

/- The compression descriptor is exactly the retained input-index set J,
selected output-row set I, and selected original rows from rowAlphabet.
Once these are specified, the compressed state must be determined.
The compression-soundness hypothesis asserts that every valid original
array admits such a descriptor giving a valid compressed array. -/
set_option linter.unusedVariables false in
structure CompressionScheme (r K : ℕ) where
  target : ∀ {p m w : ℕ} (st : RowState r p)
    (J : Finset (Fin p)) (I : Finset (Fin m)),
    (I → rowAlphabet st) → Option (Σ q, RowState r q)
  sound : ∀ {p m w : ℕ} (st : RowState r p) (A : Fin m → Fin r → ℝ),
    A ∈ validArrays st m w →
    ∃ (J : Finset (Fin p)) (I : Finset (Fin m))
      (v : I → rowAlphabet st) (q : ℕ) (st' : RowState r q),
      target (w := w) st J I v = some ⟨q,st'⟩ ∧
      q ≤ K*m ∧ 2*I.card ≤ w ∧ A ∈ validArrays st' m (w-2*I.card)

/-- Each pair (J,I) has at most 2^(p|I|) selected-sign-row descriptions. -/
theorem selected_rows_card_le {m : ℕ} (st : RowState r p) (I : Finset (Fin m)) :
    Fintype.card (I → rowAlphabet st) ≤ 2^(p*I.card) := by
  classical
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, pow_mul]
  exact Nat.pow_le_pow_left (rowAlphabet_card_le st) _

theorem descriptor_sets_card (p m : ℕ) :
    Fintype.card (Finset (Fin p) × Finset (Fin m)) = 2^(p+m) := by
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin, pow_add]

def coveredArrays {K : ℕ} (scheme : CompressionScheme r K) (st : RowState r p)
    (m w : ℕ) (J : Finset (Fin p)) (I : Finset (Fin m))
    (v : I → rowAlphabet st) : Finset (Fin m → Fin r → ℝ) :=
  if 2*I.card ≤ w then
    match scheme.target (w := w) st J I v with
    | none => ∅
    | some ⟨q,st'⟩ => if q ≤ K*m then validArrays st' m (w-2*I.card) else ∅
  else ∅

/-- Counting exact descriptors and their children: a uniform bound on
2^(p|I|) times child size yields the old array count after paying 2^(p+m)
for the index sets. -/
theorem compression_count {K : ℕ} (scheme : CompressionScheme r K) (st : RowState r p)
    (m w B : ℕ)
    (hchild : ∀ (I : Finset (Fin m)) (q : ℕ) (st' : RowState r q),
      q ≤ K*m → 2*I.card ≤ w →
      2^(p*I.card) * count st' m (w-2*I.card) ≤ B) :
    count st m w ≤ 2^(p+m) * B := by
  classical
  let candidates : Finset (Finset (Fin p) × Finset (Fin m)) := Finset.univ
  let C (d : Finset (Fin p) × Finset (Fin m)) := (Finset.univ :
    Finset (d.2 → rowAlphabet st)).biUnion (coveredArrays scheme st m w d.1 d.2)
  have hcover : validArrays st m w ⊆ candidates.biUnion C := by
    intro A hA
    obtain ⟨J,I,v,q,st',ht,hq,hw,hAc⟩ := scheme.sound st A hA
    apply Finset.mem_biUnion.mpr
    refine ⟨(J,I), Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨v, Finset.mem_univ _, ?_⟩
    simpa [coveredArrays, hw, ht, hq] using hAc
  have hC (d : Finset (Fin p) × Finset (Fin m)) : (C d).card ≤ B := by
    let L : Finset (d.2 → rowAlphabet st) := Finset.univ
    have hcap (v : d.2 → rowAlphabet st) :
        2^(p*d.2.card) * (coveredArrays scheme st m w d.1 d.2 v).card ≤ B := by
      unfold coveredArrays
      split_ifs with hw
      · split
        · simp
        · rename_i q st' ht
          split_ifs with hq
          · exact hchild d.2 q st' hq hw
          · simp
      · simp
    have hL : L.card ≤ 2^(p*d.2.card) := by
      simpa [L] using selected_rows_card_le st d.2
    by_cases hne : L.Nonempty
    · obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image L
        (fun v => (coveredArrays scheme st m w d.1 d.2 v).card) hne
      calc
        (C d).card ≤ ∑ a ∈ L, (coveredArrays scheme st m w d.1 d.2 a).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ L, (coveredArrays scheme st m w d.1 d.2 v).card :=
          Finset.sum_le_sum (fun a ha => hmax a ha)
        _ = L.card * (coveredArrays scheme st m w d.1 d.2 v).card := by simp
        _ ≤ 2^(p*d.2.card) * (coveredArrays scheme st m w d.1 d.2 v).card :=
          Nat.mul_le_mul_right _ hL
        _ ≤ B := hcap v
    · have hL0 : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [C, ← show L = Finset.univ from rfl, hL0]
  calc
    count st m w ≤ (candidates.biUnion C).card := Finset.card_le_card hcover
    _ ≤ ∑ d ∈ candidates, (C d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ candidates, B := Finset.sum_le_sum (fun d _ => hC d)
    _ = candidates.card * B := by simp
    _ = 2^(p+m) * B := by
      rw [show candidates.card = Fintype.card (Finset (Fin p) × Finset (Fin m)) from by
        simp only [candidates, Finset.card_univ], descriptor_sets_card]

/-- Any packing rank factor K and density coefficient A with 3K≤2A
suffice. Every balanced-split level costs at most (2K+1)m bits. -/
theorem balanced_interpolation_count {K A : ℕ} (scheme : CompressionScheme r K)
    (hKA : 3*K ≤ 2*A) (l : ℕ) :
    ∀ {p m w : ℕ} (st : RowState r p), p ≤ K*m → m ≤ 2^l →
      count st m w ≤ 2^(A*m*(w+3) + (2*K+1)*m*l) := by
  have hsmall (p m w l : ℕ) (st : RowState r p) (hp : p ≤ K*m) (hm : m ≤ 1) :
      count st m w ≤ 2^(A*m*(w+3)+(2*K+1)*m*l) := by
    apply (count_trivial st m w).trans
    apply Nat.pow_le_pow_right (by decide)
    have h01 : m = 0 ∨ m = 1 := by omega
    rcases h01 with rfl|rfl
    · simp
    · simp at *
      nlinarith
  induction l with
  | zero =>
    intro p m w st hp hm
    exact hsmall p m w 0 st hp (by simpa using hm)
  | succ l ih =>
    intro p m w st hp hm
    by_cases hs : m ≤ 1
    · exact hsmall p m w (l+1) st hp hs
    · let a := m/2
      let b := m-a
      have hab : a+b = m := by omega
      have ha : a ≤ 2^l := by rw [pow_succ] at hm; omega
      have hb : b ≤ 2^l := by rw [pow_succ] at hm; omega
      have hpa : p ≤ 3*K*a := by
        have h := Nat.mul_le_mul_left K (show m ≤ 3*a by omega)
        nlinarith
      have hpb : p ≤ 3*K*b := by
        have h := Nat.mul_le_mul_left K (show m ≤ 3*b by omega)
        nlinarith
      have hpart (c : ℕ) (hc : c ≤ 2^l) (hpc : p ≤ 3*K*c) :
          count st c w ≤ 2^(p+c+A*c*(w+3)+(2*K+1)*c*l) := by
        have hcomp := compression_count scheme st c w (2^(A*c*(w+3)+(2*K+1)*c*l))
          (fun I q st' hq hI => by
            have hh := ih st' hq hc (w := w-2*I.card)
            calc
              2^(p*I.card) * count st' c (w-2*I.card) ≤
                  2^(p*I.card) * 2^(A*c*(w-2*I.card+3)+(2*K+1)*c*l) :=
                Nat.mul_le_mul_left _ hh
              _ ≤ 2^(A*c*(w+3)+(2*K+1)*c*l) := by
                rw [← pow_add]
                apply Nat.pow_le_pow_right (by decide)
                have he : w-2*I.card+2*I.card = w := by omega
                have hcoef : p*I.card ≤ 2*A*c*I.card :=
                  Nat.mul_le_mul_right _ (hpc.trans (Nat.mul_le_mul_right c hKA))
                calc
                  p*I.card + (A*c*(w-2*I.card+3)+(2*K+1)*c*l) ≤
                      2*A*c*I.card + (A*c*(w-2*I.card+3)+(2*K+1)*c*l) :=
                    Nat.add_le_add_right hcoef _
                  _ = A*c*((w-2*I.card)+2*I.card+3)+(2*K+1)*c*l := by ring
                  _ = A*c*(w+3)+(2*K+1)*c*l := by rw [he])
        rw [← pow_add] at hcomp
        exact hcomp.trans_eq (by congr 1; ring)
      have hsplit := count_split st a b w
      rw [hab] at hsplit
      calc
        count st m w ≤ count st a w * count st b w := hsplit
        _ ≤ 2^(p+a+A*a*(w+3)+(2*K+1)*a*l) * 2^(p+b+A*b*(w+3)+(2*K+1)*b*l) :=
          Nat.mul_le_mul (hpart a ha hpa) (hpart b hb hpb)
        _ ≤ 2^(A*m*(w+3)+(2*K+1)*m*(l+1)) := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          have hcost : 2*p+m ≤ (2*K+1)*m := by nlinarith
          calc
            _ = (2*p+m) + (A*m*(w+3)+(2*K+1)*m*l) := by rw [← hab]; ring
            _ ≤ (2*K+1)*m + (A*m*(w+3)+(2*K+1)*m*l) :=
              Nat.add_le_add_right hcost _
            _ = A*m*(w+3)+(2*K+1)*m*(l+1) := by ring

/-- Initial compression for unrestricted input rank p. In the original
density parameter u=w/3 the extra loss is at most 1.5 p u bits. -/
theorem initial_interpolation_count {K A : ℕ} (scheme : CompressionScheme r K)
    (hKA : 3*K ≤ 2*A) (st : RowState r p) (m w l : ℕ) (hm : m ≤ 2^l) :
    count st m w ≤ 2^(p+m+(p*w)/2+A*m*(w+3)+(2*K+1)*m*l) := by
  have hcomp := compression_count scheme st m w
    (2^((p*w)/2+A*m*(w+3)+(2*K+1)*m*l))
    (fun I q st' hq hI => by
      have hh := balanced_interpolation_count scheme hKA l st' hq hm (w := w-2*I.card)
      calc
        2^(p*I.card) * count st' m (w-2*I.card) ≤
            2^(p*I.card) * 2^(A*m*(w-2*I.card+3)+(2*K+1)*m*l) :=
          Nat.mul_le_mul_left _ hh
        _ ≤ 2^((p*w)/2+A*m*(w+3)+(2*K+1)*m*l) := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          have hh1 : 2*(p*I.card) ≤ p*w := by
            have hh2 := Nat.mul_le_mul_left p hI
            nlinarith
          have hh1' : p*I.card ≤ (p*w)/2 := by omega
          have hh3 : w-2*I.card ≤ w := Nat.sub_le _ _
          have hh4 := Nat.mul_le_mul_left (A*m) (Nat.add_le_add_right hh3 3)
          omega)
  rw [← pow_add] at hcomp
  exact hcomp.trans_eq (by congr 1; ring)

#print axioms rowAlphabet_card_le
#print axioms count_split
#print axioms selected_rows_card_le
#print axioms compression_count
#print axioms balanced_interpolation_count
#print axioms initial_interpolation_count

end
end Vu.StubbornInterpolationCount
