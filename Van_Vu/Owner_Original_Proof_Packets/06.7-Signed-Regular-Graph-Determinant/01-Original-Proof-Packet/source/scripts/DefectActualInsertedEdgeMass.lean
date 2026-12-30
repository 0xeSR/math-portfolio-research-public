import scripts.DefectActualManyEdgeCompletion
import scripts.DefectActualHYMarkedDeletion
/-! Reinserting a matching into the physical punctured graph. The
actual cavity has norm at most 3/4 at every positive height and d≥3.
Therefore its column mass contraction is uniform; no unknown inverse at
inserted sites, no cancellation of unbounded intermediate kernels. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectKestenMcKayCavityGlue
namespace Vu.DefectActualInsertedEdgeMass
variable {n:ℕ}
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
local notation "sw" => Vu.DefectActualPairedEntryCap.swap
theorem cavity_three_quarters (d:ℕ) (η:ℝ) (hd:3≤d) (hη:0<η):‖g d η‖≤3/4:=by
  let u:=Vu.DefectUniformGraphEndpoint.cavityU d η
  have hu:0<u:=Vu.DefectTransportCoefficient.cavityU_pos d η hd hη.le
  have hd':(3:ℝ)≤d:=by exact_mod_cast hd
  have hh:=cavity_quadratic d η hd hη
  change η*u+((d:ℝ)-1)*u^2=1 at hh
  have hx:2*u^2≤((d:ℝ)-1)*u^2:=mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
  change ‖(u:ℂ)*Complex.I‖≤_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
  nlinarith [mul_nonneg hη.le hu.le]

theorem columns (K:M (I n)) (h:ℂ) (ε:ℝ) (he:∀i j,‖K i j-(h • (1:M (I n))) i j‖≤ε)
    (j:I n):
    ∑i,‖K i j‖≤‖h‖+(Fintype.card (I n):ℝ)*ε:=by
  calc
    _≤∑i:I n,((if i=j then ‖h‖ else 0)+ε):=by
      apply Finset.sum_le_sum;intro i _
      have hx:=norm_add_le (K i j-(h • (1:M (I n))) i j) ((h • (1:M (I n))) i j)
      rw [sub_add_cancel] at hx
      have ht:=he i j
      by_cases eq:i=j <;> simp [Matrix.one_apply,eq] at hx ht ⊢ <;> linarith
    _=_:=by simp [Finset.sum_add_distrib]
theorem sum_swap (F:I n→ℝ): (∑i,F (sw i))=∑i,F i:=by
  let E:Equiv.Perm (I n):=⟨sw,sw,swap_swap,swap_swap⟩
  exact Equiv.sum_comp E F
theorem contract (K:M (I n)) (a b:I n→ℂ) (M₀:ℝ) (hM:M₀≤7/8) (hcol:∀j,∑i,‖K i j‖≤M₀)
    (law:∀i,a i=b i-∑k,K i k*a (sw k)):
    ∑i,‖a i‖≤8*∑i,‖b i‖:=by
  have pt(i:I n):‖a i‖≤‖b i‖+∑k,‖K i k‖*‖a (sw k)‖:=by
    rw [law i];exact (norm_sub_le _ _).trans (add_le_add_left ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) _)
  have hsum: (∑i,∑k,‖K i k‖*‖a (sw k)‖)≤M₀*(∑k,‖a k‖):=by
    rw [Finset.sum_comm,←sum_swap (fun i=>‖a i‖),Finset.mul_sum]
    apply Finset.sum_le_sum;intro k _
    rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hcol _) (norm_nonneg _)
  have hx:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw [Finset.sum_add_distrib] at hx
  have hb:=mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg (s:=Finset.univ) (fun k _=>norm_nonneg (a k)))
  linarith
#print axioms cavity_three_quarters
#print axioms columns
#print axioms contract
end Vu.DefectActualInsertedEdgeMass
