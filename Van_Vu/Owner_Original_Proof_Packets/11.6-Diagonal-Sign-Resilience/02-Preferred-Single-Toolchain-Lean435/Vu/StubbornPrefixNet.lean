module

public import Vu.StubbornRoundingSlabs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Semiring
public import Vu.PortSupport

@[expose] public section

/-! The final finite tensorization and dyadic union estimate for the
conditional-normal net argument. All probabilities below are actual
uniform finite sign averages. -/
namespace Vu.StubbornPrefixNet
open scoped BigOperators
open Finset Classical
open Vu.StubbornRoundingSlabs
noncomputable section

/-- A uniform bound on the weighted geometric shell sum. -/
theorem weighted_half_sum_le (J : ℕ) :
    (∑ j ∈ range J, ((j:ℝ)+1)*(1/2:ℝ)^j) ≤ 4 := by
  have he : (∑ j ∈ range J, ((j:ℝ)+1)*(1/2:ℝ)^j) =
      4-(2*(J:ℝ)+4)*(1/2:ℝ)^J := by
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [sum_range_succ,ih,pow_succ]
      push_cast
      ring
  rw [he]
  have hn : 0 ≤ (2*(J:ℝ)+4)*(1/2:ℝ)^J := by positivity
  linarith

theorem exp_negone_le_half : Real.exp (-1)≤(1/2:ℝ) := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<2)).2
  linarith [Real.add_one_le_exp (1:ℝ)]

theorem exp_neg_nat_le_half (j : ℕ) :
    Real.exp (-(j:ℝ))≤(1/2:ℝ)^j := by
  calc
    _ = (Real.exp (-1))^j := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) exp_negone_le_half _

/-- Pointwise shell majorant using the first integer shell of |x|/h. -/
theorem laplace_shell_major (h x : ℝ) (J : ℕ) (hh : 0<h)
    (hmax : |x|/h < (J:ℝ)) :
    Real.exp (-(x/h)^2) ≤
      ∑ j ∈ range J, if |x| ≤ ((j:ℝ)+1)*h then (1/2:ℝ)^j else 0 := by
  let j := ⌊|x|/h⌋₊
  have hjlo : (j:ℝ)≤|x|/h := Nat.floor_le (by positivity)
  have hjhi : |x|/h<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have hjJ : j<J := by exact_mod_cast hjlo.trans_lt hmax
  have hjbound : |x|≤((j:ℝ)+1)*h := (div_lt_iff₀ hh).mp hjhi |>.le
  have hsq : (j:ℝ)^2≤(x/h)^2 := by
    rw [← sq_abs (x/h), abs_div, abs_of_pos hh]
    exact pow_le_pow_left₀ (Nat.cast_nonneg j) hjlo _
  have hj2 : (j:ℝ)≤(j:ℝ)^2 := by
    cases j with
    | zero => norm_num
    | succ j =>
      have h1 : (1:ℝ)≤(j+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      push_cast at h1 ⊢
      nlinarith
  calc
    _ ≤ Real.exp (-(j:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1/2:ℝ)^j := exp_neg_nat_le_half j
    _ = (if |x|≤((j:ℝ)+1)*h then (1/2:ℝ)^j else 0) := by simp [hjbound]
    _ ≤ _ := Finset.single_le_sum
      (f:=fun i : ℕ => if |x|≤((i:ℝ)+1)*h then (1/2:ℝ)^i else 0)
      (fun i _ => by split <;> positivity) (mem_range.mpr hjJ)

/-- The scalar sign-sum bound from rounded net eligibility implies
a Laplace transform bounded by a universal factor times CT. -/
theorem scalar_laplace_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (h C T : ℝ) (hh : 0<h) (hC : 0≤C) (hT : 0≤T)
    (hsmall : ∀ a≥h, cubeMass (fun b => |X v b|≤a)≤C*T*a/h) :
    cubeAvg (fun b => Real.exp (-((X v b)/h)^2)) ≤ 4*C*T := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((∑ i, |v i|)/h)
  have hmaj : ∀ b : ι→Bool, Real.exp (-(X v b/h)^2)≤
      ∑ j ∈ range J, if |X v b|≤((j:ℝ)+1)*h then (1/2:ℝ)^j else 0 := by
    intro b
    apply laplace_shell_major h _ J hh
    exact (div_le_div_of_nonneg_right (X_abs_le v b) hh.le).trans_lt hJ
  refine (cubeAvg_mono _ _ hmaj).trans ?_
  rw [cubeAvg_finsum]
  have hterm : ∀ j ∈ range J,
      cubeAvg (ι:=ι) (fun b => if |X v b|≤((j:ℝ)+1)*h then (1/2:ℝ)^j else 0) ≤
        C*T*(((j:ℝ)+1)*(1/2:ℝ)^j) := by
    intro j _
    have ha : h≤((j:ℝ)+1)*h := by nlinarith [show 0≤(j:ℝ) by positivity]
    have hmass := hsmall (((j:ℝ)+1)*h) ha
    have hmass' : cubeMass (fun b => |X v b|≤((j:ℝ)+1)*h)≤C*T*((j:ℝ)+1) := by
      calc
        _ ≤ _ := hmass
        _ = _ := by field_simp [hh.ne'] <;> ring
    calc
      _ = (1/2:ℝ)^j * cubeMass (fun b => |X v b|≤((j:ℝ)+1)*h) := by
        unfold cubeMass
        rw [← cubeAvg_const_mul]
        apply congrArg cubeAvg
        funext b
        split <;> simp_all
      _ ≤ (1/2:ℝ)^j * (C*T*((j:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hmass' (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ range J, C*T*(((j:ℝ)+1)*(1/2:ℝ)^j) := sum_le_sum hterm
    _ = C*T*(∑ j ∈ range J, ((j:ℝ)+1)*(1/2:ℝ)^j) := (mul_sum ..).symm
    _ ≤ C*T*4 := mul_le_mul_of_nonneg_left (weighted_half_sum_le J) (mul_nonneg hC hT)
    _ = _ := by ring

/-- Independent rows of uniformly random signs. -/
abbrev SignRows (k n : ℕ) := Fin k → Fin n → Bool

def rowAvg {k n : ℕ} (f : SignRows k n→ℝ) : ℝ :=
  (∑ A, f A)/(2:ℝ)^(k*n)

def rowMass {k n : ℕ} (P : SignRows k n→Prop) : ℝ :=
  rowAvg (fun A => if P A then 1 else 0)

theorem rowAvg_mono {k n : ℕ} (f g : SignRows k n→ℝ)
    (h : ∀ A, f A≤g A) : rowAvg f≤rowAvg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun A _ => h A) (by positivity)

theorem rowAvg_const_mul {k n : ℕ} (c : ℝ) (f : SignRows k n→ℝ) :
    rowAvg (fun A => c*f A)=c*rowAvg f := by
  unfold rowAvg
  rw [← mul_sum,mul_div_assoc]

theorem rowAvg_finsum {k n : ℕ} {α : Type*} (S : Finset α)
    (f : α→SignRows k n→ℝ) :
    rowAvg (fun A => ∑ x ∈ S, f x A)=∑ x ∈ S,rowAvg (f x) := by
  unfold rowAvg
  rw [sum_comm,sum_div]

theorem rowAvg_prod {k n : ℕ} (f : Fin k→(Fin n→Bool)→ℝ) :
    rowAvg (fun A => ∏ i, f i (A i)) = ∏ i, cubeAvg (f i) := by
  unfold rowAvg cubeAvg
  rw [← Fintype.prod_sum,Finset.prod_div_distrib]
  simp only [Finset.prod_const,card_univ,Fintype.card_fin]
  rw [← pow_mul,Nat.mul_comm n k]

theorem rowMass_mono {k n : ℕ} {P Q : SignRows k n→Prop}
    (h : ∀ A,P A→Q A) : rowMass P≤rowMass Q := by
  apply rowAvg_mono
  intro A
  by_cases hp : P A
  · simp [hp,h A hp]
  · by_cases hq : Q A <;> simp [hp,hq]

/-- Independent row product and exponential Markov bound. -/
theorem row_energy_tail {k n : ℕ} (v : Fin n→ℝ) (h C T D : ℝ)
    (hh : 0<h) (hC : 0≤C) (hT : 0≤T)
    (hsmall : ∀ a≥h, cubeMass (fun b => |X v b|≤a)≤C*T*a/h) :
    rowMass (fun A : SignRows k n => (∑ i, (X v (A i))^2)≤D) ≤
      Real.exp (D/h^2)*(4*C*T)^k := by
  have hm : rowMass (fun A : SignRows k n => (∑ i, (X v (A i))^2)≤D) ≤
      rowAvg (fun A : SignRows k n => Real.exp (D/h^2)*
        ∏ i, Real.exp (-(X v (A i)/h)^2)) := by
    apply rowAvg_mono
    intro A
    by_cases he : (∑ i, (X v (A i))^2)≤D
    · simp only [he,if_true,← Real.exp_sum,← Real.exp_add,← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      simp only [div_pow,sum_neg_distrib]
      rw [← sum_div]
      have hh' := div_le_div_of_nonneg_right he (sq_nonneg h)
      linarith
    · simp [he]
      positivity
  refine hm.trans ?_
  rw [rowAvg_const_mul]
  have he := rowAvg_prod (k:=k) (n:=n) (fun _ b => Real.exp (-(X v b/h)^2))
  rw [he,Finset.prod_const,card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact pow_le_pow_left₀ (cubeAvg_nonneg _ (fun _ => by positivity))
    (scalar_laplace_bound v h C T hh hC hT hsmall) k

/-- Finite union bound over any finite collection of predicates. -/
theorem rowMass_union {k n : ℕ} {α : Type*} (S : Finset α)
    (P : α→SignRows k n→Prop) :
    rowMass (fun A => ∃ x∈S,P x A) ≤ ∑ x ∈ S,rowMass (P x) := by
  rw [show (∑ x ∈ S,rowMass (P x)) =
      rowAvg (fun A => ∑ x ∈ S, if P x A then (1:ℝ) else 0) from
      (rowAvg_finsum S (fun x A => if P x A then 1 else 0)).symm]
  apply rowAvg_mono
  intro A
  by_cases h : ∃ x∈S,P x A
  · obtain ⟨x,hx,hpx⟩ := h
    have h1 : (1:ℝ) ≤ ∑ j∈S, if P j A then 1 else 0 := by
      calc
        _ = (if P x A then (1:ℝ) else 0) := by simp [hpx]
        _ ≤ _ := Finset.single_le_sum (f:=fun j=>if P j A then (1:ℝ) else 0)
          (fun j _ => by split <;> norm_num) hx
    rw [if_pos (show ∃ x∈S,P x A from ⟨x,hx,hpx⟩)]
    exact h1
  · rw [if_neg h]
    apply sum_nonneg
    intro x _
    split <;> norm_num

theorem rowMass_or {k n : ℕ} (P Q : SignRows k n→Prop) :
    rowMass (fun A => P A∨Q A)≤rowMass P+rowMass Q := by
  unfold rowMass rowAvg
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro A _
  by_cases hp : P A <;> by_cases hq : Q A <;> simp [hp,hq]

/-- Union over a fixed finite rounded net, with common scalar bound. -/
theorem fixed_net_tail {k n : ℕ} (N : Finset (Fin n→ℝ))
    (h C T D : ℝ) (hh : 0<h) (hC : 0≤C) (hT : 0≤T)
    (hsmall : ∀ v∈N, ∀ a≥h, cubeMass (fun b => |X v b|≤a)≤C*T*a/h) :
    rowMass (fun A : SignRows k n => ∃ v∈N, (∑ i, (X v (A i))^2)≤D) ≤
      (N.card:ℝ)*Real.exp (D/h^2)*(4*C*T)^k := by
  refine (rowMass_union N _).trans ?_
  calc
    _ ≤ ∑ v ∈ N, Real.exp (D/h^2)*(4*C*T)^k := by
      apply sum_le_sum
      intro v hv
      exact row_energy_tail v h C T D hh hC hT (hsmall v hv)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The operator norm event in squared-coordinate form. -/
def normGood {k n : ℕ} (K : ℝ) (A : SignRows k n) : Prop :=
    ∀ v : Fin n→ℝ, (∑ i, (X v (A i))^2) ≤ K^2*(n:ℝ)*∑ j, (v j)^2

/-- On the norm event, an integer rounded witness to a kernel vector
has row energy at most K²n². Written for an arbitrary real scale. -/
theorem rounded_energy {k n : ℕ} (K z : ℝ) (A : SignRows k n)
    (x y : Fin n→ℝ) (hnorm : normGood K A)
    (hker : ∀ i, X x (A i)=0)
    (herror : (∑ j, (y j-z*x j)^2)≤n) :
    (∑ i, (X y (A i))^2)≤K^2*(n:ℝ)^2 := by
  have heq : ∀ i, X y (A i)=X (fun j => y j-z*x j) (A i) := by
    intro i
    unfold X at hker ⊢
    simp_rw [mul_sub,sum_sub_distrib]
    have h : (∑ j, sgn (A i j)*(z*x j))=0 := by
      calc
        _ = ∑ j, z*(sgn (A i j)*x j) := by apply sum_congr rfl; intro j _; ring
        _ = z*(∑ j, sgn (A i j)*x j) := (mul_sum ..).symm
        _ = 0 := by rw [hker i,mul_zero]
    rw [h,sub_zero]
  simp_rw [heq]
  calc
    _ ≤ K^2*(n:ℝ)*(∑ j, (y j-z*x j)^2) := hnorm _
    _ ≤ K^2*(n:ℝ)*n := mul_le_mul_of_nonneg_left herror (by positivity)
    _ = _ := by ring


/-- With n−1 random rows, a net with n powers of 1/T leaves
exactly one factor 1/T after row tensorization. -/
theorem net_scale_cancel (n : ℕ) (hn : 0<n) (a b T : ℝ)
    (ha : 1≤a) (hb : 0≤b) (hT : 0<T) :
    (b/T)^n*(a*T)^(n-1)≤(a*b)^n/T := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one]
    calc
      _ = b^(n+1)*a^n/T := by
        rw [div_pow,mul_pow,pow_succ T]
        field_simp [hT.ne'] <;> ring
      _ ≤ b^(n+1)*a^(n+1)/T := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Nat.le_succ _))
          (pow_nonneg hb _)
      _ = _ := by rw [mul_pow,mul_comm (a^(n+1))]

theorem fixed_net_exponential {n : ℕ} (hn : 0<n)
    (N : Finset (Fin n→ℝ)) (h C T K Cnet L B : ℝ)
    (hh : 0<h) (hh2 : h^2=n) (hC : 1≤4*C) (hT : 0<T) (hnet : 0≤Cnet)
    (hconst : 4*C*Cnet≤Real.exp B)
    (hcard : (N.card:ℝ)≤Real.exp (-L*n)*(Cnet/T)^n)
    (hsmall : ∀ v∈N, ∀ a≥h, cubeMass (fun b => |X v b|≤a)≤C*T*a/h) :
    rowMass (fun A : SignRows (n-1) n =>
      ∃ v∈N, (∑ i, (X v (A i))^2)≤K^2*(n:ℝ)^2) ≤
        Real.exp (-(L-K^2-B)*n)/T := by
  have hCn : 0≤C := by linarith
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hExp : K^2*(n:ℝ)^2/h^2=K^2*n := by
    rw [hh2]
    field_simp [hnR.ne'] <;> ring
  refine (fixed_net_tail N h C T (K^2*(n:ℝ)^2) hh hCn hT.le hsmall).trans ?_
  rw [hExp]
  calc
    _ ≤ (Real.exp (-L*n)*(Cnet/T)^n)*Real.exp (K^2*n)*(4*C*T)^(n-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _))
        (pow_nonneg (by positivity) _)
    _ = (Real.exp (-L*n)*Real.exp (K^2*n))*((Cnet/T)^n*((4*C)*T)^(n-1)) := by ring
    _ = Real.exp ((K^2-L)*n)*((Cnet/T)^n*((4*C)*T)^(n-1)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp ((K^2-L)*n)*(((4*C)*Cnet)^n/T) :=
      mul_le_mul_of_nonneg_left (net_scale_cancel n hn (4*C) Cnet T hC hnet hT) (Real.exp_nonneg _)
    _ ≤ Real.exp ((K^2-L)*n)*(Real.exp B^n/T) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply div_le_div_of_nonneg_right _ hT.le
      exact pow_le_pow_left₀ (by positivity) hconst _
    _ = _ := by
      rw [← Real.exp_nat_mul,← mul_div_assoc,← Real.exp_add]
      congr 2
      ring

/-- The dyadic schedule pays at most 1/t0 in total, not its length.
Taking D≥4 and t0≥2^-n gives half of the desired 4^-n budget. -/
theorem dyadic_net_union {k n : ℕ} (hn : 0<n) (J : ℕ)
    (P : ℕ→SignRows k n→Prop) (t0 D : ℝ)
    (ht0 : 0<t0) (htmin : (1/2:ℝ)^n≤t0) (hD : 4≤D)
    (hb : ∀ j∈range J, rowMass (P j)≤
      Real.exp (-D*n)/((2:ℝ)^(j+1)*t0)) :
    rowMass (fun A => ∃ j∈range J,P j A) ≤ (1/2:ℝ)*(1/4:ℝ)^n := by
  refine (rowMass_union (range J) P).trans ?_
  have hsum : (∑ j ∈ range J, Real.exp (-D*n)/((2:ℝ)^(j+1)*t0)) ≤
      Real.exp (-D*n)/t0 := by
    calc
      _ = (Real.exp (-D*n)/t0)*(∑ j ∈ range J,(1/2:ℝ)^(j+1)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [div_pow,one_pow]
        field_simp [ht0.ne'] <;> ring
      _ ≤ (Real.exp (-D*n)/t0)*1 := mul_le_mul_of_nonneg_left
        (geom_shift_le_one J) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hb).trans (hsum.trans ?_)
  have hExp : Real.exp (-D*n)≤(1/2:ℝ)^(4*n) := by
    calc
      _ ≤ Real.exp (-(4*(n:ℝ))) := Real.exp_le_exp.mpr
        (by nlinarith [show 0≤(n:ℝ) by positivity])
      _ = Real.exp (-((4*n:ℕ):ℝ)) := by push_cast; ring
      _ ≤ _ := exp_neg_nat_le_half (4*n)
  calc
    _ ≤ (1/2:ℝ)^(4*n)/t0 := div_le_div_of_nonneg_right hExp ht0.le
    _ ≤ (1/2:ℝ)^(4*n)/((1/2:ℝ)^n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) htmin
    _ = (1/2:ℝ)^(3*n) := by
      rw [show 4*n=3*n+n by omega,pow_add]
      exact mul_div_cancel_right₀ _ (by positivity)
    _ ≤ (1/2:ℝ)^(2*n+1) := pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (by omega)
    _ = _ := by
      rw [pow_add,pow_mul]
      norm_num
      ring

/-- The norm-exceptional event and rare-net event each contribute at
most half of the 4^-n budget. The deterministic rounded witness
supplies the logical cover hcover. -/
theorem conditional_norm_union {k n : ℕ} (J : ℕ)
    (P : SignRows k n→Prop) (N : ℕ→SignRows k n→Prop) (K : ℝ)
    (hcover : ∀ A,P A→normGood K A→∃ j∈range J,N j A)
    (hnorm : rowMass (fun A : SignRows k n => ¬normGood K A)≤(1/2:ℝ)*(1/4:ℝ)^n)
    (hnet : rowMass (fun A => ∃ j∈range J,N j A)≤(1/2:ℝ)*(1/4:ℝ)^n) :
    rowMass P≤(1/4:ℝ)^n := by
  have hc : ∀ A,P A→(¬normGood K A)∨∃ j∈range J,N j A := by
    intro A hA
    by_cases h : normGood K A
    · exact Or.inr (hcover A hA h)
    · exact Or.inl h
  exact (rowMass_mono hc).trans ((rowMass_or _ _).trans (by linarith))

#print axioms scalar_laplace_bound
#print axioms row_energy_tail
#print axioms fixed_net_tail
#print axioms rounded_energy
#print axioms fixed_net_exponential
#print axioms dyadic_net_union
#print axioms conditional_norm_union

end
end Vu.StubbornPrefixNet
