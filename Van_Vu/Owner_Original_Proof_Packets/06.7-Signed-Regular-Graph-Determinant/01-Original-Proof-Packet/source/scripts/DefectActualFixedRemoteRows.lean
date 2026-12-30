import scripts.DefectActualRemoteJetEnergy
/-! Replace the variable single-deletion rows by the deterministic tree
rows on both sides of each cross entry. The cost remains a factor ε² times
the physical off-block energy, rather than a bound of order ε⁴ with no
Ward gain. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet Vu.DefectActualVariableRemoteBlocks Vu.DefectActualRemoteJetEnergy
namespace Vu.DefectActualFixedRemoteRows
variable {n:ℕ}
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
theorem row_differences (D:M (I n)) (h:ℂ) (δ:ℝ)
    (hw:∀i j,‖D i j-(h • (1:M (I n))) i j‖≤δ):
    mass (L D J₀-T h)≤(Fintype.card (I n):ℝ)^2*δ ∧
    mass (R D J₀-T h)≤(Fintype.card (I n):ℝ)^2*δ:=by
  have hL:L D J₀-T h=(D-h • (1:M (I n)))*J₀:=by
    unfold L T;rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul];abel
  have hR:R D J₀-T h=J₀*(D-h • (1:M (I n))):=by
    unfold R T;rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one];abel
  rw [hL,hR]
  exact ⟨bounded_mass _ _ (fun i j=>by rw [mul_J];exact hw _ _),
    bounded_mass _ _ (fun i j=>by rw [J_mul];exact hw _ _)⟩

theorem triple_entry (A B C:M (I n)) (i j:I n):
    ‖(A*B*C) i j‖ ≤ mass A*mass B*mass C:=
  (entry_le_mass _ i j).trans ((mass_mul _ _).trans (mul_le_mul_of_nonneg_right (mass_mul _ _) (mass_nonneg _)))

theorem replace_rows (D E:M (I n)) (h:ℂ) (ε:ℝ) (hh:‖h‖≤1) (hε:0≤ε)
    (hD:∀i j,‖D i j‖≤2) (hw:∀i j,‖D i j-(h • (1:M (I n))) i j‖≤8*(Fintype.card (I n):ℝ)*ε)
    (i j:I n):
    ‖(L D J₀*E*R D J₀-(T h:M (I n))*E*(T h:M (I n)):M (I n)) i j‖^2≤
      1600*(Fintype.card (I n):ℝ)^12*ε^2*(∑a,∑b,‖E a b‖^2):=by
  let c:ℝ:=Fintype.card (I n)
  have hc:0≤c:=Nat.cast_nonneg _
  have he:L D J₀*E*R D J₀-(T h:M (I n))*E*(T h:M (I n))=(L D J₀-T h)*E*R D J₀+T h*E*(R D J₀-T h):=by noncomm_ring
  have ht:mass (T h:M (I n))≤c^2*2:=by
    apply bounded_mass;intro a b
    unfold T;rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have h1:‖(1:M (I n)) a b‖≤1:=by by_cases eq:a=b <;>simp [Matrix.one_apply,eq]
    have hJ:‖(J₀:M (I n)) a b‖≤1:=by unfold Vu.DefectActualPairedEntryCap.J;split <;> simp
    have hp:‖h*((J₀:M (I n)) a b)‖≤1:=by rw [norm_mul];exact (mul_le_mul hh hJ (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    exact (norm_add_le _ _).trans (by linarith)
  have hl:=row_differences D h _ hw
  have hr:mass (R D J₀)≤c^2*3:=(mass_bounds D hD).2
  have hbound:‖(L D J₀*E*R D J₀-(T h:M (I n))*E*(T h:M (I n)):M (I n)) i j‖≤40*c^5*ε*mass E:=by
    rw [he,Matrix.add_apply]
    have h1:=(triple_entry (L D J₀-T h) E (R D J₀) i j).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hl.1 (mass_nonneg _)) hr (mass_nonneg _) (mul_nonneg (by positivity) (mass_nonneg _)))
    have h2:=(triple_entry (T h) E (R D J₀-T h) i j).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right ht (mass_nonneg _)) hl.2 (mass_nonneg _) (mul_nonneg (by positivity) (mass_nonneg _)))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [c];ring))
  have hg:=pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hcst:=mul_le_mul_of_nonneg_left (mass_square E) (sq_nonneg (40*c^5*ε))
  rw [mul_pow] at hg
  exact hg.trans (hcst.trans_eq (by dsimp only [c];ring))
#print axioms row_differences
#print axioms replace_rows
end Vu.DefectActualFixedRemoteRows
