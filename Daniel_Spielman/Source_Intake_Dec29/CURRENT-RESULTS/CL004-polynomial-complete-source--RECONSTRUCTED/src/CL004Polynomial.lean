import CL004SharpStep
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CL004Recovery
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] [DecidableEq V]

def prefixSum (f : Fin d→ℝ) (k : ℕ) : ℝ :=
    ∑ l∈univ.filter (fun l : Fin d=>l.val<k),f l

lemma prefixSum_prior (f : Fin d→ℝ) (j:Fin d) :
    prefixSum f j.val = ∑ l∈priorSet j,f l := rfl

lemma prefixSum_succ (f : Fin d→ℝ) (k:ℕ) (hk:k<d) :
    prefixSum f (k+1)=prefixSum f k+f ⟨k,hk⟩ := by
  classical
  have he : (univ.filter (fun l : Fin d=>l.val<k+1)) =
      insert ⟨k,hk⟩ (univ.filter (fun l : Fin d=>l.val<k)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    have hx: x=⟨k,hk⟩ ↔ x.val=k := Fin.ext_iff
    rw [hx]
    omega
  unfold prefixSum
  rw [he,sum_insert]
  · ring
  · simp

lemma prefix_card_eq (j:Fin d) : (priorSet j).card=j.val := by
  classical
  have h : (priorSet j).card = Fintype.card (Fin j.val) := by
    let e : {l : Fin d // l∈priorSet j} ≃ Fin j.val :=
      { toFun := fun l=>⟨l.val.val,(mem_filter.mp l.property).2⟩
        invFun := fun l=>⟨⟨l.val,lt_trans l.isLt j.isLt⟩,by simp [priorSet]; exact l.isLt⟩
        left_inv := by intro l; rfl
        right_inv := by intro l; rfl }
    simpa using Fintype.card_congr e
  simpa using h

lemma factor_polynomial (B r : ℝ) (M:ℕ) (hB : B≤M) (hr:0<r) :
    (1+B/r)*r^M ≤ (r+1)^M := by
  have hh := one_add_mul_le_pow (a:=1/r) (by linarith [one_div_nonneg.mpr hr.le]) M
  have h1 : 1+B/r ≤ (1+1/r)^M := by
    apply le_trans _ hh
    rw [mul_one_div]
    exact add_le_add_right (div_le_div_of_nonneg_right hB hr.le) _
  have he : (1+1/r)^M*r^M = (r+1)^M := by
    rw [←mul_pow]
    congr 1
    field_simp
  rw [←he]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le _)

theorem prefix_polynomial (f:Fin d→ℝ) (A B:ℝ) (M:ℕ)
    (hf:∀ l,0≤f l) (hA:0≤A) (hB:0≤B) (hM:B≤M)
    (h:∀ j,f j≤A+B*prefixSum f j.val/↑(d-j.val)) :
    ∑ j,f j≤A*d*((d:ℝ)+1)^M := by
  classical
  have hp (k:ℕ): 0≤prefixSum f k := sum_nonneg fun l _=>hf l
  have bound : ∀ k, k≤d→prefixSum f k * ((d-k:ℕ)+1:ℝ)^M ≤ A*k*((d:ℝ)+1)^M := by
    intro k
    induction k with
    | zero => intro _; simp [prefixSum]
    | succ k ih =>
      intro hk
      have hk' : k<d := by omega
      let r : ℝ := ↑(d-k)
      have hr : 0<r := by dsimp [r]; exact_mod_cast Nat.sub_pos_of_lt hk'
      have hr1 : 0≤r^M := pow_nonneg hr.le _
      have he : ((d-(k+1):ℕ)+1:ℝ)=r := by
        dsimp [r]
        exact_mod_cast (show d-(k+1)+1=d-k by omega)
      have hh : prefixSum f (k+1) ≤ A+(1+B/r)*prefixSum f k := by
        rw [prefixSum_succ f k hk']
        have hj := h ⟨k,hk'⟩
        dsimp [r] at *
        calc
          _ ≤ prefixSum f k+(A+B*prefixSum f k/↑(d-k)) := add_le_add_right hj _
          _ = _ := by ring
      rw [he]
      calc
        _ ≤ (A+(1+B/r)*prefixSum f k)*r^M :=
          mul_le_mul_of_nonneg_right hh hr1
        _ = A*r^M + ((1+B/r)*r^M)*prefixSum f k := by ring
        _ ≤ A*((d:ℝ)+1)^M + (r+1)^M*prefixSum f k := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ hA
            apply pow_le_pow_left₀ hr.le _ M
            dsimp [r]
            have hdk : d-k≤d := Nat.sub_le _ _
            exact_mod_cast (show d-k≤d+1 by omega)
          · exact mul_le_mul_of_nonneg_right (factor_polynomial B r M hM hr) (hp k)
        _ ≤ _ := by
          have hi := ih (Nat.le_of_lt hk')
          change prefixSum f k * (↑(d-k)+1)^M ≤ _ at hi
          have hi' : (r+1)^M*prefixSum f k ≤ A*k*((d:ℝ)+1)^M := by
            dsimp [r]
            rw [mul_comm]
            exact hi
          push_cast
          nlinarith
  have hd := bound d le_rfl
  have he : prefixSum f d = ∑ j,f j := by
    unfold prefixSum
    rw [filter_true_of_mem]
    intro x _
    exact x.isLt
  simpa [he] using hd

#print axioms prefix_polynomial
end
end CL004Recovery
