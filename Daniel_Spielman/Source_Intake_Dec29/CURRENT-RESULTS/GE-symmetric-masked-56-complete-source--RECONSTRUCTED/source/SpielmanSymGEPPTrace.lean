import Mathlib.Tactic

open Finset
namespace SymGEPPRecovery
noncomputable section

abbrev Side (n:ℕ):=Fin (n+1)
abbrev Ix (n:ℕ):=Side n ⊕ Side n
abbrev Mat (n:ℕ):=Ix n→Ix n→ℝ

def bRow {n:ℕ}(i:Side n):Ix n:=Sum.inr i
def lCol {n:ℕ}(i:Side n):Ix n:=Sum.inl i

def step {n:ℕ}(A:Mat n)(r c:Ix n):Mat n :=
  fun i j=>A i j-(A i c/A r c)*A r j

def trace {n:ℕ}(A:Mat n):ℕ→Mat n
  | 0=>A
  | k+1=>if h:k < n then
      step (trace A k) (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)
    else trace A k

def active {n:ℕ}(k:ℕ):Ix n→Prop
  | .inl _=>True
  | .inr i=>k ≤ i.val

/-- Entrywise local geometry required of the (unnormalized) left block. -/
structure Good {n:ℕ}(A:Mat n):Prop where
  upper_zero : ∀ i j:Side n, i.val < j.val → j.val < n → A (bRow i) (lCol j)=0
  diag_low : ∀ j:Side n, j.val < n → (7/4:ℝ) ≤ A (bRow j) (lCol j)
  diag_high : ∀ j:Side n, j.val < n → A (bRow j) (lCol j) ≤ 9/4
  lower_low : ∀ i j:Side n, j.val < i.val → j.val < n → A (bRow i) (lCol j) ≤ -3/4
  lower_abs : ∀ i j:Side n, j.val < i.val → j.val < n → |A (bRow i) (lCol j)| ≤ 5/4
  top_abs : ∀ i j:Side n, j.val < n → |A (Sum.inl i) (lCol j)| ≤ 1/4
  last_pos : ∀ i:Side n, 3/4 ≤ A (bRow i) (lCol (Fin.last n))

theorem trace_untouched {n:ℕ}(A:Mat n)(hA:Good A)(k:ℕ)(j:Side n)
    (hk:k ≤ j.val)(hj:j.val < n)(r:Ix n):
    trace A k r (lCol j)=A r (lCol j) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have hkn:k < n:=by omega
    rw [trace,dif_pos hkn]
    unfold step
    have h0 : trace A k (bRow (⟨k,by omega⟩:Side n)) (lCol j)=0 := by
      rw [ih (by omega) _]
      exact hA.upper_zero _ _ (show k < j.val by omega) hj
    rw [h0,mul_zero,sub_zero,ih (by omega) _]

theorem strict_prefix_pivot {n:ℕ}(A:Mat n)(hA:Good A)(k:ℕ)(hk:k < n)
    (r:Ix n)(hr:active k r)(hne:r≠bRow (⟨k,by omega⟩:Side n)):
    |trace A k r (lCol ⟨k,by omega⟩)| < |trace A k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)| := by
  rw [trace_untouched A hA k _ le_rfl hk r,trace_untouched A hA k _ le_rfl hk]
  have hp:=hA.diag_low (⟨k,by omega⟩:Side n) hk
  have hdpos:0 < A (bRow (⟨k,by omega⟩:Side n)) (lCol ⟨k,by omega⟩):=by linarith
  rw [abs_of_pos hdpos]
  cases r with
  | inl i =>
    linarith [hA.top_abs i (⟨k,by omega⟩:Side n) hk]
  | inr i =>
    have hik:k ≤ i.val:=hr
    have hneq:k≠i.val:=by
      intro h
      apply hne
      congr 1
      exact Fin.ext h.symm
    have hlt:k < i.val:=by omega
    change |A (bRow i) (lCol ⟨k,by omega⟩)| < _
    linarith [hA.lower_abs i (⟨k,by omega⟩:Side n) hlt hk]

theorem negative_ratio {n:ℕ}(A:Mat n)(hA:Good A)(k:ℕ)(hk:k < n)
    (r:Side n)(hr:k < r.val):
    -(trace A k (bRow r) (lCol ⟨k,by omega⟩)/
      trace A k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)) ≥ 1/3 := by
  rw [trace_untouched A hA k _ le_rfl hk,trace_untouched A hA k _ le_rfl hk]
  rw [←neg_div]
  have hd:=hA.diag_low (⟨k,by omega⟩:Side n) hk
  have hh:=hA.diag_high (⟨k,by omega⟩:Side n) hk
  have hl:=hA.lower_low r (⟨k,by omega⟩:Side n) hr hk
  apply (le_div_iff₀ (by linarith)).2
  linarith

theorem growth_lower {n:ℕ}(A:Mat n)(hA:Good A)(k:ℕ)(hk:k ≤ n)
    (r:Side n)(hr:k ≤ r.val):
    (3/4:ℝ)*(4/3)^k ≤ trace A k (bRow r) (lCol (Fin.last n)) := by
  induction k generalizing r with
  | zero => simpa [trace] using hA.last_pos r
  | succ k ih =>
    have hkn:k < n:=by omega
    let i:Side n:=⟨k,by omega⟩
    have h1:=ih (by omega) r (by omega)
    have h2:=ih (by omega) i (by dsimp [i];omega)
    have h3:=negative_ratio A hA k hkn r (by omega)
    have hpos:0 ≤ trace A k (bRow i) (lCol (Fin.last n)):=(by positivity : 0 ≤ (3/4:ℝ)*(4/3)^k).trans h2
    have hm:=mul_le_mul h3 h2 (by positivity : 0 ≤ (3/4:ℝ)*(4/3)^k) (by linarith : 0 ≤ -(trace A k (bRow r) (lCol i)/trace A k (bRow i) (lCol i)))
    rw [trace,dif_pos hkn]
    change (3/4:ℝ)*(4/3)^(k+1) ≤ trace A k (bRow r) (lCol (Fin.last n))-
      (trace A k (bRow r) (lCol i)/trace A k (bRow i) (lCol i))*trace A k (bRow i) (lCol (Fin.last n))
    rw [pow_succ]
    nlinarith [hm]

/-- Every legal maximizing pivot in the final left column is large, after
all preceding partial pivots have been forced strictly. -/
theorem final_pivot_growth {n:ℕ}(A:Mat n)(hA:Good A)(r:Ix n)
    (hmax:∀ s:Ix n,active n s→|trace A n s (lCol (Fin.last n))| ≤ |trace A n r (lCol (Fin.last n))|):
    (3/4:ℝ)*(4/3)^n ≤ |trace A n r (lCol (Fin.last n))| := by
  exact (growth_lower A hA n le_rfl (Fin.last n) (by simp)).trans
    ((le_abs_self _).trans (hmax (bRow (Fin.last n)) (by simp [active,bRow])))

#print axioms strict_prefix_pivot
#print axioms growth_lower
#print axioms final_pivot_growth
end
end SymGEPPRecovery
