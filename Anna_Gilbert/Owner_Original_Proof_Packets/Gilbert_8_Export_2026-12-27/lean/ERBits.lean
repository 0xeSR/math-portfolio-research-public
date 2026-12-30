import ERLaw
/-! Adaptive exponential tilting on the actual finite random graph
law. Eligibility of a bit cannot depend on its own value, and when
eligible, flipping it must preserve the full eligible set. -/
namespace Gilbert.ERBits
open Gilbert.ERLaw Finset Real
open scoped Classical
variable {n : ℕ}
abbrev Pool (n : ℕ) := SampleSpace n → Finset (Pair n)

def flip (i : Pair n) (b : SampleSpace n) : SampleSpace n :=
  fun j => if j=i then !(b j) else b j

lemma flip_twice (i : Pair n) (b : SampleSpace n) : flip i (flip i b) = b := by
  ext j; by_cases e : j=i <;> simp [flip,e]

def switches (i : Pair n) : Equiv.Perm (SampleSpace n) :=
  ⟨flip i,flip i,flip_twice i,flip_twice i⟩

def Free (A : Pool n) := ∀ b, ∀ i ∈ A b, A (flip i b) = A b

noncomputable def mgf (p s : ℝ) := 1+p*(exp s-1)

lemma positive (lam s : ℝ) : 0 < mgf (prob lam n) s := by
  have h : prob lam n ≤ 1 := min_le_left _ _
  have v : 0 ≤ prob lam n := le_min zero_le_one (le_max_left _ _)
  rcases v.eq_or_lt with z|z
  · simp [mgf,← z]
  unfold mgf
  nlinarith [mul_pos z (exp_pos s)]

noncomputable def tilt (p s : ℝ) (b : Bool) := (if b then exp s else 1) / mgf p s

lemma coin (s p : ℝ) (h : 0 < mgf p s) (x : Bool) :
    factor p x * tilt p s x + factor p (!x) * tilt p s (!x) = 1 := by
  cases x <;> simp only [factor,tilt,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_false,if_true] <;> field_simp <;> unfold mgf <;> ring

noncomputable def term (lam s : ℝ) (A : Pool n) (T : Finset (Pair n))
    (b : SampleSpace n) (j : Pair n) :=
  factor (prob lam n) (b j) *
    (if j∈T ∧ j∈A b then tilt (prob lam n) s (b j) else 1)

noncomputable def product (lam s : ℝ) (A : Pool n) (T : Finset (Pair n))
    (b : SampleSpace n) := ∏ j, term lam s A T b j

lemma paired (lam s : ℝ) (A : Pool n) (ha : Free A) (T : Finset (Pair n))
    (i : Pair n) (out : i ∉ T) (b : SampleSpace n) :
    product lam s A (insert i T) b + product lam s A (insert i T) (flip i b) =
    product lam s A T b + product lam s A T (flip i b) := by
  by_cases g : i ∈ A b
  · have same := ha b i g
    let U := (univ : Finset (Pair n)).erase i
    let R := ∏ j ∈ U, term lam s A T b j
    have eq (c : SampleSpace n) (P : Finset (Pair n))
        (e : c = b ∨ c = flip i b) (l : P=T ∨ P=insert i T) :
        product lam s A P c = R * term lam s A P c i := by
      unfold product
      rw [← prod_erase_mul _ _ (mem_univ i)]
      congr 1
      apply prod_congr rfl
      intro j hj
      have m := (mem_erase.mp hj).1
      rcases e with rfl|rfl <;> rcases l with rfl|rfl <;>
        simp only [term,same,mem_insert,m,false_or,flip,if_false]
    rw [eq _ _ (.inl rfl) (.inr rfl),eq _ _ (.inr rfl) (.inr rfl),
        eq _ _ (.inl rfl) (.inl rfl),eq _ _ (.inr rfl) (.inl rfl),← mul_add,← mul_add]
    have x : flip i b i = !(b i) := by simp [flip]
    simp only [term,same,x,mem_insert,g,out,and_true,if_true,if_false,
      true_or,mul_one]
    rw [coin _ _ (positive _ _)]
    cases k : b i <;> simp [factor]
  · have f : i ∉ A (flip i b) := by
      intro m
      have v := ha (flip i b) i m
      rw [flip_twice] at v
      exact g (v.symm ▸ m)
    have eq (c : SampleSpace n) (e : i ∉ A c) :
        product lam s A (insert i T) c = product lam s A T c := by
      unfold product
      apply prod_congr rfl
      intro j _
      by_cases m : j=i <;> simp [term,m,e]
    rw [eq b g,eq _ f]

theorem mass (lam s : ℝ) (A : Pool n) (ha : Free A) (T : Finset (Pair n)) :
    ∑ b, product lam s A T b = 1 := by
  induction T using Finset.induction_on with
  | empty => simpa [product,term,weight] using norm lam n
  | @insert i T h ih =>
    have q := sum_congr (s₁:=univ) rfl (fun b _ => paired lam s A ha T i h b)
    rw [sum_add_distrib,sum_add_distrib] at q
    have k (P : Finset (Pair n)) :
        (∑ b, product lam s A P (flip i b)) = ∑ b, product lam s A P b :=
      Equiv.sum_comp (switches i) _
    rw [k,k,ih] at q
    linarith

end Gilbert.ERBits
#print axioms Gilbert.ERBits.mass
