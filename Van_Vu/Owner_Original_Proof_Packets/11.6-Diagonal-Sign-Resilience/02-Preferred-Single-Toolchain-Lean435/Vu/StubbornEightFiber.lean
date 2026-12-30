module

public import Vu.StubbornCompressionScheme
public import Vu.StubbornCollisionCount

@[expose] public section

/-! Exact finite fiber bound for the eight disjoint bases.
No Haar measure, Fourier transform, or real-line density is used. -/
namespace Vu.StubbornEightFiber
set_option maxHeartbeats 150000

open scoped BigOperators
open Vu.StubbornBasePacking Vu.StubbornCompressionMap Vu.StubbornCompressionScheme
open Vu.StubbornInterpolationCount Vu.StubbornProjectionExistence Vu.StubbornCollisionCount

noncomputable section

variable {m p h : ℕ}

def blockEnum (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (j : Fin 8) :
    Fin h ≃ {i // i∈blocks j} :=
  ((blocks j).equivFinOfCardEq (hc j)).symm

def blockRead (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (x : Fin p → ℝ) (j : Fin 8) :
    Fin h → ℝ := fun a => x (blockEnum blocks hc j a)

def blockAct (B : Matrix (Fin m) (Fin p) ℝ)
    (I : Fin h ↪ Fin m) (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (j : Fin 8) :
    (Fin h → ℝ) →ₗ[ℝ] (Fin h → ℝ) :=
  (project I).comp (Fintype.linearCombination ℝ
    (fun a : Fin h => B.col (blockEnum blocks hc j a)))

/-- Restriction to one of the packed bases gives an injective block
map after the chosen coordinate projection. -/
theorem blockAct_injective (B : Matrix (Fin m) (Fin p) ℝ)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span ℝ (B.col '' (R : Set (Fin p))) : Set (Fin m→ℝ)))
    (blocks : Fin 8 → Finset (Fin p)) (hc : ∀ j, (blocks j).card=h)
    (j : Fin 8) (hsub : blocks j⊆R)
    (hind : LinearIndepOn ℝ B.col (blocks j : Set (Fin p))) :
    Function.Injective (blockAct B I blocks hc j) := by
  let F := Fintype.linearCombination ℝ (fun a : Fin h => B.col (blockEnum blocks hc j a))
  have hli₀ : LinearIndependent ℝ (fun a : {i // i∈blocks j} => B.col a) := hind
  have hli : LinearIndependent ℝ (fun a : Fin h => B.col (blockEnum blocks hc j a)) :=
    (linearIndependent_equiv (R:=ℝ) (M:=Fin m→ℝ)
      (f:=fun a : {i // i∈blocks j} => B.col a) (blockEnum blocks hc j)).mpr hli₀
  have hf : Function.Injective F := linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  have hspan : ∀ x, F x ∈ Submodule.span ℝ (B.col '' (R : Set (Fin p))) := by
    intro x
    change (∑ a, x a • B.col (blockEnum blocks hc j a)) ∈ _
    apply Submodule.sum_mem
    intro a _
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨blockEnum blocks hc j a,hsub (blockEnum blocks hc j a).property,rfl⟩)
  intro x y he
  exact hf (hinj (hspan x) (hspan y) he)

def intCastVec (h : ℕ) : (Fin h → ℤ) →+ (Fin h → ℝ) where
  toFun x i := x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem intCastVec_injective (h : ℕ) : Function.Injective (intCastVec h) := by
  intro x y he
  funext i
  have hi := congrFun he i
  change (x i : ℝ)=(y i : ℝ) at hi
  exact_mod_cast hi

def integerBlockAct (B : Matrix (Fin m) (Fin p) ℝ)
    (I : Fin h ↪ Fin m) (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (j : Fin 8) :
    (Fin h → ℤ) →+ (Fin h → ℝ) :=
  (blockAct B I blocks hc j).toAddMonoidHom.comp (intCastVec h)

theorem integerBlockAct_injective (B : Matrix (Fin m) (Fin p) ℝ)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (hinj : Set.InjOn (coordProject I)
      (Submodule.span ℝ (B.col '' (R : Set (Fin p))) : Set (Fin m→ℝ)))
    (blocks : Fin 8 → Finset (Fin p)) (hc : ∀ j, (blocks j).card=h)
    (j : Fin 8) (hsub : blocks j⊆R)
    (hind : LinearIndepOn ℝ B.col (blocks j : Set (Fin p))) :
    Function.Injective (integerBlockAct B I blocks hc j) :=
  (blockAct_injective B R I hinj blocks hc j hsub hind).comp (intCastVec_injective h)

def blockUnion (blocks : Fin 8 → Finset (Fin p)) : Finset (Fin p) :=
  Finset.univ.biUnion blocks

/-- Sum of the eight block outputs equals the projection of Bx
whenever x is zero outside the union of the blocks. -/
theorem sum_blocks_eq (B : Matrix (Fin m) (Fin p) ℝ)
    (I : Fin h ↪ Fin m) (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h)
    (hd : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (x : Fin p → ℝ) (hx : ∀ i, i∉blockUnion blocks → x i=0) :
    (∑ j, blockAct B I blocks hc j (blockRead blocks hc x j)) = project I (act B x) := by
  classical
  simp only [blockAct,LinearMap.comp_apply]
  rw [← map_sum]
  congr 1
  simp only [Fintype.linearCombination_apply,blockRead,act]
  calc
    ∑ j, ∑ a, x (blockEnum blocks hc j a) • B.col (blockEnum blocks hc j a) =
        ∑ j, ∑ i ∈ blocks j, x i • B.col i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Equiv.sum_comp (blockEnum blocks hc j) (fun i => x i • B.col i)]
      exact (Finset.sum_subtype (blocks j) (fun _ => Iff.rfl) (fun i : Fin p => x i • B.col i)).symm
    _ = ∑ i ∈ blockUnion blocks, x i • B.col i := by
      symm
      apply Finset.sum_biUnion
      intro i _ j _ hij
      exact hd i j hij
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [hx i hi]

def signCode (x : ℝ) : Bool := decide (x=1)

theorem signCode_decode (x : ℝ) (hx : x = -1 ∨ x = 1) :
    (bitSign (signCode x) : ℝ) = x := by
  rcases hx with rfl | rfl <;> norm_num [signCode,bitSign]

theorem signCode_inj {x y : ℝ} (hx : x = -1 ∨ x=1) (hy : y = -1 ∨ y=1)
    (he : signCode x=signCode y) : x=y := by
  rw [← signCode_decode x hx,← signCode_decode y hy,he]

def blockBits (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (x : Fin p→ℝ) (j : Fin 8) :
    Fin h→Bool := fun a => signCode (x (blockEnum blocks hc j a))

def tupleCode (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (x : Fin p→ℝ) : EightVectors h :=
  (((blockBits blocks hc x 0,blockBits blocks hc x 1),
    (blockBits blocks hc x 2,blockBits blocks hc x 3)),
   ((blockBits blocks hc x 4,blockBits blocks hc x 5),
    (blockBits blocks hc x 6,blockBits blocks hc x 7)))

theorem blockBits_eq_of_tuple {blocks : Fin 8 → Finset (Fin p)}
    {hc : ∀ j, (blocks j).card=h} {x y : Fin p→ℝ}
    (he : tupleCode blocks hc x=tupleCode blocks hc y) (j : Fin 8) :
    blockBits blocks hc x j=blockBits blocks hc y j := by
  fin_cases j
  · exact congrArg (fun t : EightVectors h => t.1.1.1) he
  · exact congrArg (fun t : EightVectors h => t.1.1.2) he
  · exact congrArg (fun t : EightVectors h => t.1.2.1) he
  · exact congrArg (fun t : EightVectors h => t.1.2.2) he
  · exact congrArg (fun t : EightVectors h => t.2.1.1) he
  · exact congrArg (fun t : EightVectors h => t.2.1.2) he
  · exact congrArg (fun t : EightVectors h => t.2.2.1) he
  · exact congrArg (fun t : EightVectors h => t.2.2.2) he

theorem integerBlockAct_bits (B : Matrix (Fin m) (Fin p) ℝ)
    (I : Fin h ↪ Fin m) (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (x : Fin p→ℝ)
    (hx : x∈signVectors p) (j : Fin 8) :
    integerBlockAct B I blocks hc j (signVector h (blockBits blocks hc x j)) =
      blockAct B I blocks hc j (blockRead blocks hc x j) := by
  change blockAct B I blocks hc j
    (intCastVec h (signVector h (blockBits blocks hc x j))) = _
  congr 1
  funext a
  exact signCode_decode (x (blockEnum blocks hc j a)) ((mem_signVectors x).mp hx _)

def sumEight (L : Fin 8 → ((Fin h→ℤ) →+ (Fin h→ℝ))) :
    EightVectors h → (Fin h→ℝ) :=
  sumMap
    (sumMap (sumMap (L 0 ∘ signVector h) (L 1 ∘ signVector h))
      (sumMap (L 2 ∘ signVector h) (L 3 ∘ signVector h)))
    (sumMap (sumMap (L 4 ∘ signVector h) (L 5 ∘ signVector h))
      (sumMap (L 6 ∘ signVector h) (L 7 ∘ signVector h)))

theorem sumEight_code (B : Matrix (Fin m) (Fin p) ℝ)
    (I : Fin h ↪ Fin m) (blocks : Fin 8 → Finset (Fin p))
    (hc : ∀ j, (blocks j).card=h) (x : Fin p→ℝ) (hx : x∈signVectors p) :
    sumEight (integerBlockAct B I blocks hc) (tupleCode blocks hc x) =
      ∑ j, blockAct B I blocks hc j (blockRead blocks hc x j) := by
  simp only [sumEight,sumMap,tupleCode,Function.comp_apply,integerBlockAct_bits B I blocks hc x hx]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
  abel

/-- Fixed compression output fixes every deleted input coordinate. -/
theorem compressed_eq_deleted (B : Matrix (Fin m) (Fin p) ℝ)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m) (x y : Fin p→ℝ)
    (he : compressMap B R I x=compressMap B R I y) (i : Fin p) (hi : i∉R) :
    x i=y i := by
  let J := Finset.univ \ R
  let j : {i // i∈J} := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hh := congrFun he (Fin.castAdd h (J.equivFin j))
  rw [compress_left,compress_left] at hh
  simpa [J,j] using hh

/-- Within a compression fiber, equality outside the eight blocks
forces the sum of the eight block outputs to be equal. -/
theorem block_sum_same (B : Matrix (Fin m) (Fin p) ℝ)
    (R : Finset (Fin p)) (I : Fin h ↪ Fin m)
    (blocks : Fin 8 → Finset (Fin p)) (hc : ∀ j, (blocks j).card=h)
    (hd : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (x y : Fin p→ℝ)
    (he : compressMap B R I x=compressMap B R I y)
    (hout : ∀ i, i∉blockUnion blocks → x i=y i) :
    (∑ j, blockAct B I blocks hc j (blockRead blocks hc x j)) =
      ∑ j, blockAct B I blocks hc j (blockRead blocks hc y j) := by
  have hzero : ∀ i, i∉blockUnion blocks → (x-y) i=0 := by
    intro i hi
    change x i-y i=0
    exact sub_eq_zero.mpr (hout i hi)
  have hsum := sum_blocks_eq B I blocks hc hd (x-y) hzero
  have hread : ∀ j, blockRead blocks hc (x-y) j =
      blockRead blocks hc x j-blockRead blocks hc y j := fun _ => rfl
  simp_rw [hread,map_sub] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have hproj : project I (act B x)=project I (act B y) := by
    funext j
    have hh := congrFun he (Fin.natAdd (Finset.univ \ R).card j)
    rw [compress_right,compress_right] at hh
    exact hh
  rw [hproj,sub_self] at hsum
  exact sub_eq_zero.mp hsum

/-- The explicit remaining hypothesis of the compression scheme
follows from the finite eight-block collision theorem. -/
theorem eight_fiber_bound : EightFiberBound := by
  classical
  intro m p B R I blocks hr hinj hd hblock z
  let h := I.card
  have hc : ∀ j, (blocks j).card=h := fun j => (hblock j).2.1
  let U := blockUnion blocks
  let D := R \ U
  let T := compressMap B R (outputEmbedding I)
  let L := integerBlockAct B (outputEmbedding I) blocks hc
  have hL : ∀ j, Function.Injective (L j) := by
    intro j
    exact integerBlockAct_injective B R (outputEmbedding I) hinj blocks hc j
      (hblock j).1 (hblock j).2.2.1
  have hUs : U⊆R := by
    intro i hi
    obtain ⟨j,_,hij⟩ := Finset.mem_biUnion.mp hi
    exact (hblock j).1 hij
  have hUcard : U.card=8*h := by
    rw [show U=Finset.univ.biUnion blocks from rfl,Finset.card_biUnion]
    · simp [hc,Nat.nsmul_eq_mul]
    · intro i _ j _ hij
      exact hd i j hij
  have hDcard : D.card=R.card-8*h := by
    rw [show D=R\U from rfl,Finset.card_sdiff_of_subset hUs,hUcard]
  let S : Finset (Fin p→ℝ) := (signVectors p).filter (fun x => T x=z)
  let tag : (Fin p→ℝ) → ({i // i∈D} → Bool) := fun x i => signCode (x i)
  have hcap : ∀ b ∈ (Finset.univ : Finset ({i // i∈D}→Bool)),
      (S.filter (fun x=>tag x=b)).card≤70^h := by
    intro b _
    let F := S.filter (fun x=>tag x=b)
    by_cases hn : F.Nonempty
    · obtain ⟨x₀,hx₀⟩ := hn
      have hdata : ∀ x∈F, x∈signVectors p ∧ T x=z ∧ tag x=b := by
        intro x hx
        obtain ⟨hxS,ht⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxsign,hT⟩ := Finset.mem_filter.mp hxS
        exact ⟨hxsign,hT,ht⟩
      have hsame : ∀ x∈F, ∀ y∈F, ∀ i, i∉U → x i=y i := by
        intro x hx y hy i hi
        by_cases hir : i∈R
        · let a : {i // i∈D} := ⟨i,Finset.mem_sdiff.mpr ⟨hir,hi⟩⟩
          have hc := congrFun ((hdata x hx).2.2.trans (hdata y hy).2.2.symm) a
          exact signCode_inj ((mem_signVectors x).mp (hdata x hx).1 i)
            ((mem_signVectors y).mp (hdata y hy).1 i) hc
        · exact compressed_eq_deleted B R (outputEmbedding I) x y
            ((hdata x hx).2.1.trans (hdata y hy).2.1.symm) i hir
      let a := sumEight L (tupleCode blocks hc x₀)
      let G : Finset (EightVectors h) := Finset.univ.filter (fun t => sumEight L t=a)
      have hG : G.card≤70^h := eight_independent_block_bound h L hL a
      apply (Finset.card_le_card_of_injOn (tupleCode blocks hc) (t:=G) ?_ ?_).trans hG
      · intro x hx
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change sumEight L (tupleCode blocks hc x)=sumEight L (tupleCode blocks hc x₀)
        rw [sumEight_code B (outputEmbedding I) blocks hc x (hdata x hx).1,
          sumEight_code B (outputEmbedding I) blocks hc x₀ (hdata x₀ hx₀).1]
        exact block_sum_same B R (outputEmbedding I) blocks hc hd x x₀
          ((hdata x hx).2.1.trans (hdata x₀ hx₀).2.1.symm) (hsame x hx x₀ hx₀)
      · intro x hx y hy he
        funext i
        by_cases hi : i∈U
        · obtain ⟨j,_,hij⟩ := Finset.mem_biUnion.mp hi
          let a := (blockEnum blocks hc j).symm ⟨i,hij⟩
          have hh := congrFun (blockBits_eq_of_tuple he j) a
          change signCode (x (blockEnum blocks hc j a)) =
            signCode (y (blockEnum blocks hc j a)) at hh
          have hei : (blockEnum blocks hc j a : Fin p)=i := by simp [a]
          rw [hei] at hh
          exact signCode_inj ((mem_signVectors x).mp (hdata x hx).1 i)
            ((mem_signVectors y).mp (hdata y hy).1 i) hh
        · exact hsame x hx y hy i hi
    · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      change F.card≤70^h
      simp [he]
  change S.card≤2^(R.card-8*h)*70^h
  have hh := card_le_target_mul_fiber S
    (Finset.univ : Finset ({i // i∈D}→Bool)) tag (70^h)
    (fun _ _ => Finset.mem_univ _) hcap
  simpa [Fintype.card_fun,Fintype.card_coe,hDcard] using hh

/-- The explicit compression scheme with no fiber hypothesis remaining. -/
def eightCompressionScheme (r : ℕ) : CompressionScheme r 8 :=
  scheme_of_fiber_bound eight_fiber_bound r

#print axioms eight_fiber_bound
#print axioms eightCompressionScheme

end
end Vu.StubbornEightFiber
