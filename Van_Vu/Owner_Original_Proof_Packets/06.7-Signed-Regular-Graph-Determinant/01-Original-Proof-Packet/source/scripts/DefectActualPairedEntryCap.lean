import scripts.DefectActualEntryCap
/-! For one or two simultaneously deleted marked edges, entrywise HY
closeness to the tree matrix yields a *numeric* deleted-kernel entry
cap. The proof is uniform, finite and uses no inverse-tail bound. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap
namespace Vu.DefectActualPairedEntryCap
abbrev I (n : ℕ):=Fin n × Bool
variable {n : ℕ}
def swap (i : I n):I n:=(i.1,!i.2)
@[simp] theorem swap_swap (i : I n) : swap (swap i)=i:=by cases i;simp [swap]
@[simp] theorem swap_ne (i : I n) : swap i≠i:=by rcases i with ⟨i,b⟩;cases b <;> simp [swap]
theorem swap_eq_iff (i j : I n) : swap i=j ↔ i=swap j:=by
  constructor <;> intro h
  · simpa only [swap_swap] using (congrArg swap h)
  · simpa only [swap_swap] using (congrArg swap h)
def J : M (I n):=fun i j=>if swap i=j then 1 else 0
def T (h : ℂ):M (I n):=1+h • J
def K₀ (m h : ℂ):M (I n):=m • 1-(m*h) • J
theorem J_mul (A : M (I n)) (i j : I n) : (J*A : M (I n)) i j=A (swap i) j:=by
  simp [J,Matrix.mul_apply,ite_mul]
theorem mul_J (A : M (I n)) (i j : I n) : (A*J : M (I n)) i j=A i (swap j):=by
  simp [J,Matrix.mul_apply,mul_ite,swap_eq_iff]
theorem T_mul (A : M (I n)) (h : ℂ) (i j : I n) : (T h*A : M (I n)) i j=A i j+h*A (swap i) j:=by
  rw [T,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,J_mul,smul_eq_mul]
theorem tree_precondition (m h : ℂ) (hm : h*(1+m*h)=m) :
    (T h*(1-K₀ m h*J):M (I n))=1 :=by
  ext i j
  rw [T_mul,Matrix.sub_apply,Matrix.sub_apply,mul_J,mul_J]
  simp only [K₀,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,J,swap_eq_iff,swap_swap]
  by_cases h0 : i=j
  · subst j
    simp [Ne.symm (swap_ne i),swap_ne i]
    ring
  · by_cases h1 : i=swap j
    · subst i
      simp [swap_ne j,Ne.symm (swap_ne j),swap_swap]
      linear_combination hm
    · simp [h0,h1,swap_eq_iff,swap_swap]
theorem tree_entry (m h : ℂ) (hm : ‖m‖≤1) (hh : ‖h‖≤1) (i j : I n) : ‖K₀ m h i j‖≤1:=by
  by_cases h0 : i=j
  · subst j;simp [K₀,J,swap_ne,hm]
  · by_cases h1 : swap i=j
    · simp [K₀,J,h0,h1,norm_mul]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using hh)
    · simp [K₀,J,h0,h1]
theorem literal_cap (D K : M (I n)) (m h : ℂ) (hn : n≤2) (hh : ‖h‖≤1) (hm : ‖m‖≤1)
    (ht : h*(1+m*h)=m) (hD : D=K+K*J*D)
    (he : ∀ i j,‖K i j-K₀ m h i j‖≤1/16) (i j : I n) :
    ‖D i j‖≤32 := by
  have hK (k l : I n) : ‖K k l‖≤2:=by
    have hw:=norm_add_le (K k l-K₀ m h k l) (K₀ m h k l)
    rw [sub_add_cancel] at hw
    linarith [he k l,tree_entry m h hm hh k l]
  have hu (k l : I n) : ‖(T h*K : M (I n)) k l‖≤4:=by
    rw [T_mul];refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hw:=mul_le_mul_of_nonneg_right hh (norm_nonneg (K (swap k) l))
    linarith [hK k l,hK (swap k) l]
  have hz (k l : I n) : ‖(T h*(K-K₀ m h)*J : M (I n)) k l‖≤1/8:=by
    rw [mul_J,T_mul,Matrix.sub_apply,Matrix.sub_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hw:=mul_le_mul_of_nonneg_right hh (norm_nonneg (K (swap k) (swap l)-K₀ m h (swap k) (swap l)))
    linarith [he k (swap l),he (swap k) (swap l)]
  have hc : (Fintype.card (I n):ℝ)≤4:=by
    simp only [I,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    exact_mod_cast (show n*2≤4 by omega)
  exact (actual_compression_cap D K _ (T h) J hD (tree_precondition m h ht) 4 (1/8)
    hu hz (by linarith) i j).trans (by linarith)
#print axioms tree_precondition
#print axioms literal_cap
end Vu.DefectActualPairedEntryCap
