import scripts.DefectActualCovarianceTraces
/-! On a fixed actual graph the full bit kernel, not just its dominant
Ward diagonal, is invariant up to one scalar under the two tree-deletion
rows. This feeds the actual real switch-variance and half-drift constants. -/
noncomputable section
open scoped Classical BigOperators
open Vu.DefectActualCovarianceTraces Vu.DefectActualWeightedCross
  Vu.DefectActualConditionalSwitchDrift Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualTransformedCovariance
def U (t : ℝ) (i j : Bool) : ℂ:=if i=j then 1 else (t:ℂ)*Complex.I

theorem one_bit (t : ℝ) (i i' : Bool) (x y : ℂ) :
    (∑ a : Bool,∑ b : Bool,U t i a*star (U t i' b)*(if a=b then x else y))=
      (1+(t:ℂ)^2)*(if i=i' then x else y) := by
  cases i <;> cases i' <;>
    simp [Fintype.sum_bool,U,Complex.star_def] <;> ring_nf <;> simp

theorem two_bits (t : ℝ) (i i' j j' : Bool) (x y z : ℂ) :
    (∑ a : Bool,∑ c : Bool,U t i a*star (U t i' c)*
      (∑ b : Bool,∑ e : Bool,U t j b*star (U t j' e)*choose3 a c b e x y z))=
       (1+(t:ℂ)^2)^2*choose3 i i' j j' x y z := by
  have hinner (a c : Bool) :
      (∑ b : Bool,∑ e : Bool,U t j b*star (U t j' e)*choose3 a c b e x y z)=
        (1+(t:ℂ)^2)*choose3 a c j j' x y z := by
    by_cases H : a=c
    · simpa only [choose3,if_pos H] using one_bit t j j' x y
    · simpa only [choose3,if_neg H] using one_bit t j j' y z
  simp_rw [hinner,show ∀ (A S B:ℂ),A*(S*B)=S*(A*B) from fun _ _ _=>by ring,
    ←Finset.mul_sum]
  have houter (a c : Bool) : choose3 a c j j' x y z=
       if a=c then (if j=j' then x else y) else (if j=j' then y else z) := rfl
  simp_rw [houter]
  rw [one_bit]
  ring

variable {N d : ℕ} (g : RegularGraph N d)
def transformed (η t : ℝ) (i j : Bool) (e f : Edge g) : ℂ :=
  ∑ a : Bool,∑ b : Bool,U t i a*U t j b*C g η a b e f

theorem product_expand (η t : ℝ) (i i' j j' : Bool) (e f : Edge g) :
    transformed g η t i j e f*star (transformed g η t i' j' e f)=
      ∑ a : Bool,∑ c : Bool,U t i a*star (U t i' c)*
      (∑ b : Bool,∑ k : Bool,U t j b*star (U t j' k)*
       (C g η a b e f*star (C g η c k e f))) := by
  simp only [transformed,Fintype.sum_bool,star_add,star_mul]
  ring

set_option maxHeartbeats 850000 in
theorem actual_transformed_covariance (η t : ℝ) (hη : 0<η) (hd : 0<d)
    (i i' j j' : Bool) :
    (𝔼 e : Edge g,𝔼 f : Edge g,transformed g η t i j e f*star (transformed g η t i' j' e f))=
      (1+(t:ℂ)^2)^2*(𝔼 e : Edge g,𝔼 f : Edge g,C g η i j e f*star (C g η i' j' e f)) := by
  let x : ℂ:=((resolvent g η).trace.im/η:ℝ)
  let y : ℂ:=(d:ℂ)⁻¹*(((resolvent g η).trace.re:ℝ):ℂ)
  let z : ℂ:=((d:ℂ)⁻¹)^2*((N:ℂ)-(η:ℂ)*(((resolvent g η).trace.im:ℝ):ℂ))
  have hc (a c b k : Bool) :
      (𝔼 e : Edge g,𝔼 f : Edge g,C g η a b e f*star (C g η c k e f))=
      choose3 a c b k (x / (N:ℂ)^2) (y / (N:ℂ)^2) (z / (N:ℂ)^2) := by
    rw [conjugated_covariance g hd η hη]
    dsimp only [choose3]
    split <;> split <;> rfl
  simp_rw [product_expand g η t i i' j j']
  simp only [Finset.expect_sum_comm,←Finset.mul_expect,hc]
  exact two_bits t i i' j j' _ _ _

#print axioms two_bits
#print axioms actual_transformed_covariance
end Vu.DefectActualTransformedCovariance
