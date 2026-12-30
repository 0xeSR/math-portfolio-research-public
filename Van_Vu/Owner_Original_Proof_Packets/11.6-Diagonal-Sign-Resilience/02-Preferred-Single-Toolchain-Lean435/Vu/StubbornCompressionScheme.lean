module

public import Vu.StubbornCompressionMap
public import Vu.StubbornInterpolationCount
public import Mathlib.Combinatorics.Pigeonhole
@[expose] public section

/-!
# Connect exact compression to the finite interpolation recursion

The only hypothesis of the resulting CompressionScheme is the
explicit eight-basis sign-cube fiber bound. The chosen descriptor
stores R (the complement of the deleted set) and I (selected rows),
with their selected original sign row values. This has exactly the
same enumeration size as storing the deleted set.
-/
namespace Vu.StubbornCompressionScheme

open scoped BigOperators
open Vu.StubbornBasePacking Vu.StubbornCompressionMap
open Vu.StubbornInterpolationCount Vu.StubbornProjectionExistence

noncomputable section

variable {r p m q w : ℕ}

def arrayMatrix (st : RowState r p) (A : Fin m → Fin r → ℝ) :
    Matrix (Fin m) (Fin p) ℝ := fun i j => st.rowMap (A i) j

def descriptorMatrix (st : RowState r p) (I : Finset (Fin m))
    (a : I → rowAlphabet st) : Matrix (Fin m) (Fin p) ℝ :=
  fun i j => if hi : i∈I then st.rowMap (a ⟨i,hi⟩) j else 0

def descriptorMap (st : RowState r p) (R : Finset (Fin p)) (I : Finset (Fin m))
    (a : I → rowAlphabet st) :
    (Fin p → ℝ) →ₗ[ℝ] (Fin ((Finset.univ \ R).card+I.card) → ℝ) :=
  compressMap (descriptorMatrix st I a) R (outputEmbedding I)

/-- Compressed state is determined by st and T, using a canonical
right inverse chosen from T alone. -/
def compressedState (st : RowState r p)
    (T : (Fin p→ℝ)→ₗ[ℝ](Fin q→ℝ)) (hs : Function.Surjective T) :
    RowState r q where
  space := LinearMap.range (st.rowEmbed.comp (transposeMap T))
  rank_le := (LinearMap.finrank_range_le (st.rowEmbed.comp (transposeMap T))).trans_eq
    (Module.finrank_fin_fun ℝ)
  rowMap := (transposeMap (chosenRightInverse T)).comp st.rowMap
  rowEmbed := st.rowEmbed.comp (transposeMap T)
  rowEmbed_range := rfl
  rowMap_embed := by
    apply LinearMap.ext
    intro x
    change transposeMap (chosenRightInverse T)
      (st.rowMap (st.rowEmbed (transposeMap T x))) = x
    have hh := LinearMap.congr_fun st.rowMap_embed (transposeMap T x)
    change st.rowMap (st.rowEmbed (transposeMap T x)) = transposeMap T x at hh
    rw [hh]
    have ht := congrArg transposeMap (chosenRightInverse_spec T hs)
    rw [transpose_comp,transpose_id] at ht
    exact LinearMap.congr_fun ht x

/-- Target descriptor is deterministic whenever its map is surjective. -/
def schemeTarget (st : RowState r p) (R : Finset (Fin p)) (I : Finset (Fin m))
    (a : I → rowAlphabet st) : Option (Σ q, RowState r q) := by
  classical
  let T := descriptorMap st R I a
  exact if hs : Function.Surjective T then
    some ⟨(Finset.univ \ R).card+I.card,compressedState st T hs⟩
  else none

def selectedArrayRows (st : RowState r p) (A : Fin m → Fin r → ℝ)
    (hA : ∀ i, A i ∈ rowAlphabet st) (I : Finset (Fin m)) :
    I → rowAlphabet st := fun i => ⟨A i,hA i⟩

theorem descriptorMap_eq_array (st : RowState r p) (A : Fin m → Fin r → ℝ)
    (hA : ∀ i, A i ∈ rowAlphabet st) (R : Finset (Fin p))
    (I : Finset (Fin m)) :
    descriptorMap st R I (selectedArrayRows st A hA I) =
      compressMap (arrayMatrix st A) R (outputEmbedding I) := by
  apply compressMap_eq_of_selected_rows
  intro i j
  have hi : outputEmbedding I i∈I := (I.equivFin.symm i).property
  simp [descriptorMatrix,hi,arrayMatrix,selectedArrayRows]

/-- All original rows remain in the compressed state's sign alphabet. -/
theorem rows_in_compressed (st : RowState r p) (A : Fin m → Fin r → ℝ)
    (hA : ∀ i, A i∈rowAlphabet st) (R : Finset (Fin p)) (I : Finset (Fin m))
    (hr : I.card=rankOn (K:=ℝ) (arrayMatrix st A).col R)
    (hinj : Set.InjOn (coordProject (outputEmbedding I))
      (Submodule.span ℝ ((arrayMatrix st A).col '' (R : Set (Fin p))) : Set (Fin m→ℝ)))
    (hs : Function.Surjective (compressMap (arrayMatrix st A) R (outputEmbedding I))) :
    ∀ i, A i∈rowAlphabet (compressedState st (compressMap (arrayMatrix st A) R (outputEmbedding I)) hs) := by
  intro i
  obtain ⟨hsign,hspace⟩ := (mem_rowAlphabet st (A i)).mp (hA i)
  apply (mem_rowAlphabet _ _).mpr
  refine ⟨hsign,?_⟩
  let T := compressMap (arrayMatrix st A) R (outputEmbedding I)
  let Q := chosenRightInverse T
  have hrow := row_factorization (arrayMatrix st A) R (outputEmbedding I) hr hinj i
  change st.rowMap (A i) = transposeMap T (transposeMap Q (st.rowMap (A i))) at hrow
  change A i ∈ LinearMap.range (st.rowEmbed.comp (transposeMap T))
  refine ⟨transposeMap Q (st.rowMap (A i)),?_⟩
  change st.rowEmbed (transposeMap T (transposeMap Q (st.rowMap (A i)))) = A i
  rw [← hrow]
  exact st.rowEmbed_apply_rowMap (A i) hspace

/-- Each old good sign input maps by T to a new good sign input.
The full output signs are preserved exactly by B=BQ T. -/
theorem good_inputs_image (st : RowState r p) (A : Fin m → Fin r → ℝ)
    (R : Finset (Fin p)) (I : Finset (Fin m))
    (hr : I.card=rankOn (K:=ℝ) (arrayMatrix st A).col R)
    (hinj : Set.InjOn (coordProject (outputEmbedding I))
      (Submodule.span ℝ ((arrayMatrix st A).col '' (R : Set (Fin p))) : Set (Fin m→ℝ)))
    (hs : Function.Surjective (compressMap (arrayMatrix st A) R (outputEmbedding I))) :
    let T := compressMap (arrayMatrix st A) R (outputEmbedding I)
    ∀ x∈goodInputs st A, T x∈goodInputs (compressedState st T hs) A := by
  let B := arrayMatrix st A
  let T := compressMap B R (outputEmbedding I)
  let Q := chosenRightInverse T
  dsimp only
  intro x hx
  obtain ⟨hxsign,hout⟩ := (mem_goodInputs st A x).mp hx
  have hact : ∀ i, act B x i = -1 ∨ act B x i = 1 := by
    intro i
    simpa [act_apply,B,arrayMatrix,isSignOutput] using hout i
  apply (mem_goodInputs _ A _).mpr
  refine ⟨(mem_signVectors _).mpr (compress_sign B R (outputEmbedding I) x
    ((mem_signVectors x).mp hxsign) hact),?_⟩
  intro i
  have hf := (compress_chosen_factorization B R (outputEmbedding I) hr hinj).2
  have hf' := congrFun (LinearMap.congr_fun hf x) i
  change act B x i = act B (Q (T x)) i at hf'
  have hval : (∑ j, (transposeMap Q (st.rowMap (A i))) j * T x j) =
      (∑ j, st.rowMap (A i) j * x j) := by
    rw [transpose_dot]
    simpa [act_apply,B,arrayMatrix] using hf'.symm
  change (∑ j, (transposeMap Q (st.rowMap (A i))) j * T x j) = -1 ∨
    (∑ j, (transposeMap Q (st.rowMap (A i))) j * T x j) = 1
  rw [hval]
  exact hout i

/-- Exact arithmetic of the weaker 2/3-per-basis density gain
from the eight-basis collision bound. -/
theorem density_arithmetic (p r h q w n t : ℕ)
    (hdim : q+r=p+h) (hr : 8*h≤r)
    (hf : n≤t*(2^(r-8*h)*70^h))
    (hd : 2^(3*p)≤2^w*n^3) (ht : t≤2^q) :
    2*h≤w ∧ 2^(3*q)≤2^(w-2*h)*t^3 := by
  have h70 : (70 : ℕ)^(3*h)≤2^(19*h) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (70:ℕ)^3≤2^19) h
  have hpw : n^3 ≤ t^3*2^(3*r-5*h) := by
    calc
      n^3 ≤ (t*(2^(r-8*h)*70^h))^3 := Nat.pow_le_pow_left hf _
      _ = t^3*2^(3*(r-8*h))*70^(3*h) := by
        rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (r-8*h) 3,Nat.mul_comm h 3]
        ring
      _ ≤ t^3*2^(3*(r-8*h))*2^(19*h) := Nat.mul_le_mul_left _ h70
      _ = t^3*2^(3*r-5*h) := by
        rw [mul_assoc,←pow_add]
        congr 2
        omega
  have hmul : 2^(3*q+2*h)*2^(3*r-5*h)≤(2^w*t^3)*2^(3*r-5*h) := by
    rw [←pow_add]
    have he : 3*q+2*h+(3*r-5*h)=3*p := by omega
    rw [he]
    exact hd.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left (2^w) hpw)
  have hcore := Nat.le_of_mul_le_mul_right hmul (by positivity : 0<2^(3*r-5*h))
  have hwt : 2^(3*q+2*h)≤2^(w+3*q) := by
    apply hcore.trans
    rw [pow_add,Nat.mul_comm 3 q,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 3)
  have hw := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp hwt
  have hw' : 2*h≤w := by omega
  refine ⟨hw',?_⟩
  have hcan : 2^(3*q)*2^(2*h)≤(2^(w-2*h)*t^3)*2^(2*h) := by
    rw [←pow_add]
    calc
      2^(3*q+2*h) ≤ 2^w*t^3 := hcore
      _ = (2^(w-2*h)*t^3)*2^(2*h) := by
        rw [mul_assoc,mul_comm (t^3),←mul_assoc,←pow_add,Nat.sub_add_cancel hw']
  exact Nat.le_of_mul_le_mul_right hcan (by positivity)

/-- A finite image covers the input with no larger than the specified
fiber multiplicity. -/
theorem card_le_target_mul_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (U : Finset β) (f : α→β) (M : ℕ)
    (hmaps : ∀ x∈S, f x∈U)
    (hcap : ∀ y∈U, (S.filter (fun x => f x=y)).card≤M) :
    S.card≤U.card*M := by
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _ ∈ U, M := Finset.sum_le_sum hcap
    _ = _ := by simp [Nat.nsmul_eq_mul]

/-- The one discrete convolution estimate needed to discharge the
interpolation compression scheme. It concerns the entire sign cube,
so it also upper bounds any subset fiber. -/
def EightFiberBound : Prop :=
  ∀ {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    (R : Finset (Fin p)) (I : Finset (Fin m))
    (blocks : Fin 8 → Finset (Fin p)),
    I.card=rankOn (K:=ℝ) B.col R →
    Set.InjOn (coordProject (outputEmbedding I))
      (Submodule.span ℝ (B.col '' (R : Set (Fin p))) : Set (Fin m→ℝ)) →
    (∀ i j, i≠j → Disjoint (blocks i) (blocks j)) →
    (∀ j, blocks j⊆R ∧ (blocks j).card=I.card ∧
      LinearIndepOn ℝ B.col (blocks j : Set (Fin p)) ∧
      Submodule.span ℝ (B.col '' (blocks j : Set (Fin p))) =
        Submodule.span ℝ (B.col '' (R : Set (Fin p)))) →
    ∀ z : Fin ((Finset.univ \ R).card+I.card) → ℝ,
      ((signVectors p).filter (fun x => compressMap B R (outputEmbedding I) x=z)).card≤
        2^(R.card-8*I.card)*70^I.card

theorem signVectors_card (p : ℕ) : (signVectors p).card=2^p := by
  unfold signVectors
  rw [Fintype.card_piFinset_const]
  norm_num

theorem goodInputs_card_le_sign (st : RowState r p) (A : Fin m → Fin r → ℝ) :
    (goodInputs st A).card≤2^p := by
  classical
  rw [← signVectors_card p]
  exact Finset.card_filter_le ..

/-- All of the compression scheme except the explicitly stated
finite eight-basis convolution bound. No other assumption is needed. -/
def scheme_of_fiber_bound (hfiber : EightFiberBound) (r : ℕ) :
    CompressionScheme r 8 where
  target := fun {_ _ _} st R I a => schemeTarget st R I a
  sound := by
    intro p m w st A hA
    obtain ⟨hrows,hden⟩ := (mem_validArrays st A w).mp hA
    let B := arrayMatrix st A
    obtain ⟨R,hR,hbudget,blocks,hd,hblock⟩ :=
      linear_base_packing_compression (K:=ℝ) 8 B.col Finset.univ
    obtain ⟨I,hr,hinj⟩ := exists_selected_rows B R
    let q := (Finset.univ \ R).card+I.card
    have hblockCard : ∀ j, (blocks j).card=I.card := by
      intro j
      obtain ⟨hsub,hind,hspan⟩ := hblock j
      have he : rankOn (K:=ℝ) B.col (blocks j)=(blocks j).card := by
        simpa [rankOn] using Vu.StubbornVectorPacking.reachable_inter_card B.col (blocks j) (blocks j) hind (by simp)
      unfold rankOn at he
      rw [hspan] at he
      exact he.symm.trans hr.symm
    have hblocks' : ∀ j, blocks j⊆R ∧ (blocks j).card=I.card ∧
        LinearIndepOn ℝ B.col (blocks j : Set (Fin p)) ∧
        Submodule.span ℝ (B.col '' (blocks j : Set (Fin p))) =
          Submodule.span ℝ (B.col '' (R : Set (Fin p))) := by
      intro j
      exact ⟨(hblock j).1,hblockCard j,(hblock j).2⟩
    have h8 : 8*I.card≤R.card := by
      let C : Finset (Fin p) := Finset.univ.biUnion blocks
      have hcard : C.card=8*I.card := by
        rw [show C=Finset.univ.biUnion blocks from rfl,Finset.card_biUnion]
        · simp [hblockCard,Nat.nsmul_eq_mul]
        · intro i _ j _ hij
          exact hd i j hij
      rw [← hcard]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨j,_,hxj⟩ := Finset.mem_biUnion.mp hx
      exact (hblock j).1 hxj
    have hfull : rankOn (K:=ℝ) B.col Finset.univ≤m := by
      have hh : Module.finrank ℝ (Submodule.span ℝ
          (B.col '' (Finset.univ : Finset (Fin p)))) ≤
          Module.finrank ℝ (⊤ : Submodule ℝ (Fin m→ℝ)) :=
        Submodule.finrank_mono le_top
      simpa [rankOn] using hh
    have hrm : I.card≤m := by
      rw [hr]
      exact (rankOn_mono B.col hR).trans hfull
    have hq : q≤8*m := by
      dsimp [q]
      have hb : (Finset.univ \ R).card≤8*(m-I.card) := by
        apply hbudget.trans
        rw [← hr]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hs := compress_surjective_at_rank B R (outputEmbedding I) hr hinj
    let T := compressMap B R (outputEmbedding I)
    let st' := compressedState st T hs
    let a := selectedArrayRows st A hrows I
    have hdesc : descriptorMap st R I a=T := descriptorMap_eq_array st A hrows R I
    have htarget : schemeTarget st R I a=some ⟨q,st'⟩ := by
      unfold schemeTarget
      rw [hdesc,dif_pos hs]
    have hmaps : ∀ x∈goodInputs st A, T x∈goodInputs st' A :=
      good_inputs_image st A R I hr hinj hs
    have hcap : ∀ y∈goodInputs st' A,
        ((goodInputs st A).filter (fun x => T x=y)).card≤2^(R.card-8*I.card)*70^I.card := by
      intro y _
      apply (Finset.card_le_card (t := (signVectors p).filter (fun x => T x=y)) ?_).trans
        (hfiber B R I blocks hr hinj hd hblocks' y)
      intro x hx
      obtain ⟨hxg,hxy⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(mem_goodInputs st A x).mp hxg |>.1,hxy⟩
    have hcnt := card_le_target_mul_fiber (goodInputs st A) (goodInputs st' A)
      T (2^(R.card-8*I.card)*70^I.card) hmaps hcap
    have hdim : q+R.card=p+I.card := by
      have he := Finset.card_sdiff_add_card_eq_card hR
      simp only [Finset.card_univ,Fintype.card_fin] at he
      dsimp [q]
      omega
    have hnew := density_arithmetic p R.card I.card q w
      (goodInputs st A).card (goodInputs st' A).card hdim h8 hcnt hden
      (goodInputs_card_le_sign st' A)
    refine ⟨R,I,a,q,st',htarget,hq,hnew.1,?_⟩
    exact (mem_validArrays st' A (w-2*I.card)).mpr
      ⟨rows_in_compressed st A hrows R I hr hinj hs,hnew.2⟩

#print axioms density_arithmetic
#print axioms scheme_of_fiber_bound

end
end Vu.StubbornCompressionScheme
