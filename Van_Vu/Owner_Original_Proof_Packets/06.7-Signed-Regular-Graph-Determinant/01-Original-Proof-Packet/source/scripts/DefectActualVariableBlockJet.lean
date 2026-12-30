import scripts.DefectActualManyEdgeCompletion
/-! A direct second-order cross-block remainder for simultaneous physical
deletions. It uses only the literal two resolvent equations: in particular
no inverse norm is an additional assumption. The diagonal base can vary
with all old graph/mark data. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualEntryCap
namespace Vu.DefectActualVariableBlockJet
variable {I : Type*} [Fintype I] [DecidableEq I]
def L (D J:M I):M I:=1+D*J
def R (D J:M I):M I:=1+J*D
theorem inverse_from_deletion (D K J:M I) (hD : D=K+K*J*D) :
    L D J*(1-K*J)=1:=by
  apply Matrix.mul_eq_one_comm.mpr
  have he:=congrArg (·*J) hD
  change D*J=(K+K*J*D)*J at he
  rw [Matrix.add_mul] at he
  unfold L
  calc
    _=1+D*J-(K*J+K*J*D*J):=by noncomm_ring
    _=1:=by rw [←he];abel
theorem difference (D K D₀ K₀ J:M I) (hD : D=K+K*J*D) (h₀ : D₀=K₀+K₀*J*D₀):
    D-D₀=L D₀ J*(K-K₀)*R D J:=by
  have he: (1-K₀*J)*(D-D₀)=(K-K₀)*R D J:=by
    unfold R
    calc
      _=(D-D₀)-(K₀*J*D-K₀*J*D₀):=by noncomm_ring
      _=((K+K*J*D)-(K₀+K₀*J*D₀))-(K₀*J*D-K₀*J*D₀):=by
        exact congrArg (·-(K₀*J*D-K₀*J*D₀)) (congrArg₂ (·-·) hD h₀)
      _=_:=by noncomm_ring
  have hw:=congrArg ((L D₀ J)*·) he
  simpa only [←Matrix.mul_assoc,inverse_from_deletion _ _ _ h₀,Matrix.one_mul] using hw
theorem residual (D K D₀ K₀ J:M I) (hD : D=K+K*J*D) (h₀ : D₀=K₀+K₀*J*D₀):
    D-D₀-L D₀ J*(K-K₀)*R D₀ J=
      L D₀ J*(K-K₀)*J*L D₀ J*(K-K₀)*R D J:=by
  have hd:=difference D K D₀ K₀ J hD h₀
  calc
    _=L D₀ J*(K-K₀)*(R D J-R D₀ J):=by
      rw [Matrix.mul_sub (L D₀ J*(K-K₀))];exact congrArg (·-(L D₀ J*(K-K₀)*R D₀ J)) hd
    _=L D₀ J*(K-K₀)*(J*(D-D₀)):=by unfold R;congr 1;rw [Matrix.mul_sub];abel
    _=_:=by rw [hd];noncomm_ring

def mass (A:M I):ℝ:=∑i,∑j,‖A i j‖
omit [DecidableEq I] in
theorem mass_nonneg (A:M I):0 ≤ mass A:=Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))
omit [DecidableEq I] in
theorem entry_le_mass (A:M I) (i j:I): ‖A i j‖ ≤ mass A:=by
  exact (Finset.single_le_sum (fun l _=>norm_nonneg (A i l)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun k=>∑l,‖A k l‖) (fun k _=>Finset.sum_nonneg (fun l _=>norm_nonneg _)) (Finset.mem_univ i))
omit [DecidableEq I] in
theorem mass_mul (A B:M I):mass (A*B) ≤ mass A*mass B:=by
  change (∑i,∑j,‖(A*B) i j‖)≤(∑i,∑k,‖A i k‖)*mass B
  rw [Finset.sum_mul];apply Finset.sum_le_sum;intro i _
  calc
    _≤∑j,∑k,‖A i k‖*‖B k j‖:=by
      apply Finset.sum_le_sum;intro j _
      simpa only [Matrix.mul_apply,norm_mul] using norm_sum_le Finset.univ (fun k=>A i k*B k j)
    _=∑k,‖A i k‖*(∑j,‖B k j‖):=by rw [Finset.sum_comm];simp only [Finset.mul_sum]
    _≤∑k,‖A i k‖*mass B:=by
      apply Finset.sum_le_sum;intro k _
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun k=>∑j,‖B k j‖)
        (fun k _=>Finset.sum_nonneg (fun j _=>norm_nonneg _)) (Finset.mem_univ k)) (norm_nonneg _)
    _=_:=by rw [Finset.sum_mul]
omit [DecidableEq I] in
theorem bounded_mass (A:M I) (δ : ℝ) (ha : ∀i j,‖A i j‖≤δ) :
    mass A≤(Fintype.card I:ℝ)^2*δ:=by
  refine (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>ha i j))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
omit [DecidableEq I] in
theorem mass_square (A:M I) :
    mass A^2≤(Fintype.card I:ℝ)^2*(∑i,∑j,‖A i j‖^2):=by
  have hx:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun t:I×I=>‖A t.1 t.2‖)
  simpa only [Fintype.sum_prod_type,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,pow_two,mass] using hx
theorem residual_entry_bound (D K D₀ K₀ J:M I) (hD : D=K+K*J*D) (h₀ : D₀=K₀+K₀*J*D₀)
    (δ : ℝ) (he : ∀i j,‖(K-K₀) i j‖≤δ) (i j:I):
    ‖(D-D₀-L D₀ J*(K-K₀)*R D₀ J) i j‖^2≤
       (mass (L D₀ J)^2*mass J*mass (R D J))^2*(Fintype.card I:ℝ)^6*δ^2*
       (∑a,∑b,‖(K-K₀) a b‖^2):=by
  let E:=K-K₀
  let c:=mass (L D₀ J)^2*mass J*mass (R D J)
  have hc:0≤c:=by dsimp [c];exact mul_nonneg (mul_nonneg (sq_nonneg _) (mass_nonneg _)) (mass_nonneg _)
  have hcin : ‖(D-D₀-L D₀ J*(K-K₀)*R D₀ J) i j‖≤c*mass E^2:=by
    rw [residual D K D₀ K₀ J hD h₀]
    refine (entry_le_mass _ _ _).trans ?_
    calc
      _ ≤ mass (L D₀ J)*mass E*mass J*mass (L D₀ J)*mass E*mass (R D J):=by
        iterate 4
          refine (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg _))
        exact mass_mul _ _
      _=_:=by dsimp [c];ring
  have h1:=pow_le_pow_left₀ (mass_nonneg E) (bounded_mass E δ he) 2
  have h2:=mass_square E
  have h3:=mul_le_mul h1 h2 (sq_nonneg (mass E)) (sq_nonneg _)
  have h4:=mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  have h5:=pow_le_pow_left₀ (norm_nonneg _) hcin 2
  calc
    _≤(c*mass E^2)^2:=h5
    _=c^2*(mass E^2*mass E^2):=by ring
    _≤_:=h4.trans_eq (by dsimp [c,E];ring)
#print axioms inverse_from_deletion
#print axioms difference
#print axioms residual
#print axioms mass_mul
#print axioms residual_entry_bound
end Vu.DefectActualVariableBlockJet
