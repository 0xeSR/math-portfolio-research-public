import ERTilt
/-! Compare two independent-edge laws through the nested coupling.
The original (row) graph has parameter p and its thinned (column)
subgraph has parameter q. -/
namespace Gilbert.ERCouple
open Gilbert.ERLaw Gilbert.ERTilt Finset Real
open scoped Classical

noncomputable def joint (p q : ℝ) (x y : Bool) :=
  if x then if y then q else p-q else if y then 0 else 1-p

variable {n : ℕ} {p q : ℝ}

noncomputable def mass (p q : ℝ) (b c : SampleSpace n) :=
  ∏ i : Pair n, joint p q (b i) (c i)

lemma nn (a : 0 < q) (k : q < p) (l : p ≤ 1) (b c : SampleSpace n) :
    0 ≤ mass p q b c := by
  exact prod_nonneg fun i _ => by unfold joint; split_ifs <;> linarith

def Below (c b : SampleSpace n) := ∀ i, c i = true → b i = true

lemma nested {b c : SampleSpace n} (h : mass p q b c ≠ 0) : Below c b := by
  intro i t
  by_contra x
  exact h (prod_eq_zero (mem_univ i) (by simp [joint,t,x]))

lemma marginal (q : ℝ) :
    ∑ c : SampleSpace n, ∏ i, factor q (c i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Pair n) (b : Bool) => factor q b)]
  simp [factor]

lemma indicator (p q : ℝ) (b c : SampleSpace n) (S : Finset (Pair n)) :
    (∏ i : Pair n, if i∈S then
      (if c i then joint p q (b i) (c i) else 0) else joint p q (b i) (c i)) =
      if ∀ i ∈ S, c i = true then mass p q b c else 0 := by
  split
  · rename_i h
    apply prod_congr rfl
    intro i _
    by_cases t : i ∈ S
    · simp [t,h i t]
    · simp [t]
  · rename_i h
    push_neg at h
    obtain ⟨i,t,u⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [t,u])

lemma retain (hp : 0 < p) (q : ℝ) (b : SampleSpace n) (S : Finset (Pair n))
    (on : ∀ i ∈ S, b i = true) :
    (∑ c : SampleSpace n, if ∀ i∈S, c i = true then mass p q b c else 0) =
      (∏ i, factor p (b i)) * (q/p)^S.card := by
  let f (i : Pair n) (v : Bool) := if i∈S then
    (if v then joint p q (b i) v else 0) else joint p q (b i) v
  have e (i : Pair n) : (∑ v, f i v) = factor p (b i) * (if i∈S then q/p else 1) := by
    by_cases h : i ∈ S
    · simp [f,h,joint,on i h,factor,mul_div_cancel₀ _ hp.ne']
    · cases k : b i <;> simp [f,h,joint,k,factor]
  have x : (∑ c : SampleSpace n, if ∀ i∈S, c i = true then mass p q b c else 0) =
      ∑ c : SampleSpace n, ∏ i, f i (c i) := by
    exact sum_congr rfl fun c _ => (indicator p q b c S).symm
  rw [x,← Fintype.prod_sum f]
  simp only [e,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

lemma absent (hq : 0 < q) (k : q < p) (l : p ≤ 1) (c : SampleSpace n)
    (S : Finset (Pair n)) :
    (∑ b : SampleSpace n, if ∀ i∈S, b i = false then mass p q b c else 0) ≤
      (∏ i, factor q (c i)) * exp (-((S.card:ℝ)*(p-q))) := by
  let f (i : Pair n) (v : Bool) := if i∈S then
    (if v then 0 else joint p q v (c i)) else joint p q v (c i)
  have e (i : Pair n) : (∑ v, f i v) ≤
      factor q (c i) * (if i∈S then exp (-(p-q)) else 1) := by
    by_cases h : i ∈ S
    · cases u : c i
      · simp only [f,h,u,Fintype.sum_bool,joint,factor,Bool.false_eq_true,if_true,if_false,zero_add]
        have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-(p-q))) (show 0 ≤ 1-q by linarith)
        nlinarith [mul_nonneg hq.le (sub_nonneg.mpr k.le)]
      · simp [f,h,u,joint,factor]; positivity
    · cases u : c i <;> simp [f,h,u,joint,factor]
  have x : (∑ b : SampleSpace n, if ∀ i∈S, b i = false then mass p q b c else 0) =
      ∑ b : SampleSpace n, ∏ i, f i (b i) := by
    apply sum_congr rfl
    intro b _
    split
    · rename_i h
      apply prod_congr rfl
      intro i _
      by_cases t : i ∈ S
      · simp [f,t,h i t]
      · simp [f,t]
    · rename_i h
      push_neg at h
      obtain ⟨i,t,u⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f,t,u])).symm
  rw [x,← Fintype.prod_sum f]
  have m (i : Pair n) : 0 ≤ ∑ v, f i v := by
    apply sum_nonneg
    intro v _
    unfold f joint; split_ifs <;> linarith
  have z := prod_le_prod (s:=univ) (fun i _ => m i) (fun i _ => e i)
  simpa only [prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,
    ← Real.exp_nat_mul,mul_neg] using z

end Gilbert.ERCouple
#print axioms Gilbert.ERCouple.retain
#print axioms Gilbert.ERCouple.absent
