import scripts.DefectActualRootSchurLipschitz
/-! Old regular-graph incident and two-hop reference entries yield a
true root-minor model, with explicit constants and no unknown inverse
or deleted-graph hypothesis. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualRootInverseCap Vu.DefectActualRootSchurLipschitz
namespace Vu.DefectActualRootSchurComparison
variable {N:ℕ}
def cap (I:Type*) [Fintype I] (m:ℂ):ℝ:=‖m⁻¹‖+budget I m
def loss (I:Type*) [Fintype I] (m:ℂ) (ε:ℝ):ℝ:=
  ε+(Fintype.card I:ℝ)^2*(4*cap I m*ε+4*((Fintype.card I:ℝ)*(‖m⁻¹‖*ε)*budget I m))
theorem actual (T : Set (Fin N)) (H:M (Fin N)) (hH:H.IsHermitian) (z m:ℂ) (hz:0<z.im)
    (x y:Fin N) (hx:x∉T) (hy:y∉T) (a₀ b₀:T→ℂ) (k₀:ℂ) (ε:ℝ) (hm:m≠0) (hε:0≤ε) (h1:ε≤1)
    (hA:∀u v:T,‖green H z u.val v.val-(m • (1:M T)) u v‖≤ε)
    (hs:(Fintype.card T:ℝ)*(‖m⁻¹‖*ε)≤1/2)
    (ha:∀u:T,‖green H z x u.val-a₀ u‖≤ε) (hb:∀u:T,‖green H z u.val y-b₀ u‖≤ε)
    (ha₀:∀u,‖a₀ u‖≤1) (hb₀:∀u,‖b₀ u‖≤1) (hxy:‖green H z x y-k₀‖≤ε):
    ‖maskedDeletedGreen H T z x y-(k₀-sum3 a₀ b₀ (m⁻¹ • (1:M T)))‖≤loss T m ε:=by
  let A:=(green H z).submatrix (Subtype.val : T→Fin N) (Subtype.val : T→Fin N)
  let a:=fun u:T=>green H z x u.val
  let b:=fun u:T=>green H z u.val y
  have hunit:=principal_unit T H hH z hz
  have hB0(u v:T):‖(m⁻¹ • (1:M T)) u v‖≤cap T m:=by
    unfold cap;have hn:0≤budget T m:=by unfold budget;positivity
    by_cases hu:u=v <;> simp [Matrix.one_apply,hu] <;> positivity
  have hB(u v:T):‖A⁻¹ u v‖≤cap T m:=(inverse_entry A m ε hunit hm hε hA hs u v).trans
    (le_add_of_nonneg_left (norm_nonneg _))
  have hb1(u:T):‖b u‖≤2:=by
    have hh:=norm_add_le (b u-b₀ u) (b₀ u);rw [sub_add_cancel] at hh
    exact hh.trans (by linarith [hb u,hb₀ u])
  have hcap:0≤cap T m:=by unfold cap budget;positivity
  have hbound:=schur_error a b a₀ b₀ A⁻¹ (m⁻¹ • (1:M T)) 2 (cap T m) _ ε (by norm_num) hcap hε
    ha hb (inv_lipschitz A m ε hunit hm hε hA hs) (fun u=>(ha₀ u).trans (by norm_num)) hb1 hB hB0
  have he:maskedDeletedGreen H T z x y=green H z x y-principalSchurCorrection H T z x y:=by
    simp only [maskedDeletedGreen,dif_pos hx,dif_pos hy]
    exact congrArg (fun U : M (Tᶜ : Set (Fin N))=>U ⟨x,hx⟩ ⟨y,hy⟩) (green_deleted_principal T H hH z hz)
  have hsum:principalSchurCorrection H T z x y=sum3 a b A⁻¹:=by
    simp only [principalSchurCorrection,Matrix.mul_apply,Matrix.submatrix_apply,sum3,Finset.sum_mul,A,a,b,id_eq]
    rw [Finset.sum_comm]
  rw [he,hsum,show green H z x y-sum3 a b A⁻¹-(k₀-sum3 a₀ b₀ (m⁻¹ • (1:M T)))=
    (green H z x y-k₀)-(sum3 a b A⁻¹-sum3 a₀ b₀ (m⁻¹ • (1:M T))) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add hxy hbound).trans_eq (by unfold loss;ring))
#print axioms actual
end Vu.DefectActualRootSchurComparison
