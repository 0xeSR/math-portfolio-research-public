import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
open Finset
open scoped InnerProductSpace BigOperators
namespace SpielmanGSWGeneral
noncomputable section

variable {n : ℕ}
def signScalar (b : Bool) : ℝ := if b then 1 else -1
def signs (s : Fin n → Bool) : Fin n → ℝ := fun i=>signScalar (s i)
def avg (f : (Fin n → Bool) → ℝ) : ℝ := (∑ s, f s)/(Fintype.card (Fin n→Bool):ℝ)

lemma avg_const (c : ℝ) : avg (n:=n) (fun _=>c)=c := by
  unfold avg
  simp

lemma avg_add (f g : (Fin n→Bool)→ℝ) : avg (fun s=>f s+g s)=avg f+avg g := by
  unfold avg
  rw [Finset.sum_add_distrib]
  ring

lemma avg_sub (f g : (Fin n→Bool)→ℝ) : avg (fun s=>f s-g s)=avg f-avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib]
  ring

lemma avg_mul_const (f : (Fin n→Bool)→ℝ) (c : ℝ) :
    avg (fun s=>c*f s)=c*avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

lemma avg_mono (f g : (Fin n→Bool)→ℝ) (h : ∀ s, f s≤g s) : avg f≤avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _=>h s) (by positivity)

lemma avg_sum {ι : Type*} [Fintype ι] (f : ι → (Fin n→Bool) → ℝ) :
    avg (fun s=>∑ i, f i s)=∑ i, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

lemma sign_sq (b : Bool) : signScalar b^2=1 := by cases b <;> norm_num [signScalar]
lemma sign_neg (b : Bool) : signScalar (!b)= -signScalar b := by cases b <;> norm_num [signScalar]

def flipAt (i : Fin n) (s : Fin n→Bool) : Fin n→Bool :=
  fun j => if j=i then !(s j) else s j

lemma flipAt_involutive (i : Fin n) : Function.Involutive (flipAt i) := by
  intro s
  funext j
  by_cases h : j=i <;> simp [flipAt,h]

def flipEquiv (i : Fin n) : (Fin n→Bool) ≃ (Fin n→Bool) :=
  { toFun := flipAt i, invFun := flipAt i, left_inv := flipAt_involutive i, right_inv := flipAt_involutive i }

lemma sign_corr (i j : Fin n) :
    avg (fun s=>signs s i*signs s j)=(if i=j then 1 else 0) := by
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl,signs,← sq,sign_sq]
    exact avg_const 1
  · rw [if_neg h]
    unfold avg
    have he : (∑ s : Fin n→Bool, signs s i*signs s j)=0 := by
      have he' := Equiv.sum_comp (flipEquiv i) (fun s=>signs s i*signs s j)
      have hflip : ∀ s : Fin n→Bool, signs (flipEquiv i s) i*signs (flipEquiv i s) j =
          -(signs s i*signs s j) := by
        intro s
        change signScalar (flipAt i s i)*signScalar (flipAt i s j)=_
        simp [signs,flipAt,sign_neg,Ne.symm h]
      simp_rw [hflip,Finset.sum_neg_distrib] at he'
      linarith
    rw [he,zero_div]

def qform (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n→ℝ) : ℝ :=
  ∑ i, ∑ j, x i*C i j*x j

theorem avg_qform (C : Matrix (Fin n) (Fin n) ℝ) :
    avg (fun s=>qform C (signs s))=Matrix.trace C := by
  unfold qform Matrix.trace
  simp_rw [avg_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hmean (j : Fin n) : avg (fun s=>signs s i*C i j*signs s j) =
        C i j*(if i=j then 1 else 0) := by
    have he : (fun s=>signs s i*C i j*signs s j) =
        (fun s=>C i j*(signs s i*signs s j)) := by
      funext s
      ring
    rw [he,avg_mul_const,sign_corr]
  simp_rw [hmean]
  simp [mul_ite]

theorem avg_linear_square (u : Fin n→ℝ) :
    avg (fun s=>(∑ i, u i*signs s i)^2)=∑ i, u i^2 := by
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j=>u i*u j
  have he : (fun s=>(∑ i, u i*signs s i)^2)=(fun s=>qform C (signs s)) := by
    funext s
    unfold qform C
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he,avg_qform]
  simp [Matrix.trace,C,pow_two]

/-- If C has unit diagonal and its quadratic form is bounded by s times
the identity, the average absolute normalized error on uniformly random
bounded signs is at most 2(s−1). -/
theorem mostly_identity (C : Matrix (Fin n) (Fin n) ℝ) (hn : 0<n) (s : ℝ)
    (hs : 1≤s) (hdiag : ∀ i,C i i=1)
    (hcap : ∀ x : Fin n→ℝ, qform C x≤s*∑ i,x i^2) :
    avg (fun z=>|qform C (signs z)/(n:ℝ)-1|)≤2*(s-1) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hnorm (z : Fin n→Bool) : ∑ i, (signs z i)^2=(n:ℝ) := by simp [signs,sign_sq]
  have htr : Matrix.trace C=(n:ℝ) := by simp [Matrix.trace,hdiag]
  have hbound (z : Fin n→Bool) : qform C (signs z)/(n:ℝ)≤s := by
    apply (div_le_iff₀ hnR).mpr
    simpa only [hnorm] using hcap (signs z)
  calc
    _ ≤ avg (fun z => (s-1)+(s-qform C (signs z)/(n:ℝ))) := by
      apply avg_mono
      intro z
      rw [abs_le]
      constructor <;> linarith [hbound z]
    _ = _ := by
      rw [avg_add,avg_const,avg_sub,avg_const]
      have he : (fun z=>qform C (signs z)/(n:ℝ)) = (fun z=>(n:ℝ)⁻¹*qform C (signs z)) := by
        funext z; ring
      rw [he,avg_mul_const,avg_qform,htr]
      field_simp
      ring

#print axioms sign_corr
#print axioms avg_qform
#print axioms avg_linear_square
#print axioms mostly_identity
end
end SpielmanGSWGeneral
