import SimplexReduction
import RankTwoCoefficients
open Finset Polynomial
namespace FFCProj
noncomputable section
/-- Cleared normalized elementary coefficients: at u_i=λ_i/(1-λ_i),
∏(1+u_i) times the root coefficient generating polynomial. -/
def kernel {d:ℕ} (u:Fin d→ℝ) : ℝ[X] := ∏ i,(1+C (u i)*(1+X))

theorem kernel_factor {d:ℕ}(u:Fin d→ℝ)(hu:∀i,0≤u i):
 kernel u=C (∏i,(1+u i))*(∏i,(1+C (u i/(1+u i))*X)) := by
  unfold kernel
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  have h : (1+u i)*(u i/(1+u i))=u i := by
    rw [mul_comm]; exact div_mul_cancel₀ _ (by linarith [hu i])
  have he := congrArg (fun a:ℝ=>C a : ℝ→ℝ[X]) h
  simp only [map_mul,map_add,map_one] at he ⊢
  linear_combination -(X:ℝ[X])*he

/-- Every linear coefficient functional of the actual cleared generating
polynomial satisfies the simplex-reduction pair law. -/
theorem kernel_pair_affine {d:ℕ}(b : ℝ[X] →ₗ[ℝ] ℝ) : PairAffine (fun x:Fin d→ℝ=>b (kernel x)) := by
  classical
  intro x i j hij
  let rem := ((univ:Finset (Fin d)).erase i).erase j
  let R := ∏ a∈rem,(1+C (x a)*(1+X))
  let D : ℝ[X] := 1+X
  let W := R*D
  let Q := R*D^2
  refine ⟨b R +(x i+x j)*b W,b Q,?_⟩
  intro u v huv
  let y := Function.update (Function.update x i u) j v
  change b (kernel y)=_
  have hyi : y i=u := by simp [y,Function.update_of_ne hij]
  have hyj : y j=v := by simp [y]
  have hrem : (∏ a∈rem,(1+C (y a)*(1+X)))=R := by
    apply prod_congr rfl;intro a ha
    have hi := Finset.ne_of_mem_erase ((Finset.mem_erase.mp ha).2)
    have hj := Finset.ne_of_mem_erase ha
    simp [y,Function.update_of_ne hi,Function.update_of_ne hj]
  have e : kernel y=R+(x i+x j) • W+(u*v) • Q := by
    have e1 := prod_erase_mul (univ:Finset (Fin d)) (fun a=>1+C (y a)*(1+X)) (mem_univ i)
    have e2 := prod_erase_mul ((univ:Finset (Fin d)).erase i) (fun a=>1+C (y a)*(1+X))
      (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
    unfold kernel
    rw [←e1,←e2]
    change (∏a∈rem,(1+C (y a)*(1+X)))*(1+C (y j)*(1+X))*(1+C (y i)*(1+X))=_
    rw [hrem,hyi,hyj,←huv]
    simp only [W,Q,D,Polynomial.smul_eq_C_mul,map_mul,map_add]
    ring
  rw [e]
  simp [mul_comm]

#print axioms kernel_factor
#print axioms kernel_pair_affine
end
end FFCProj
