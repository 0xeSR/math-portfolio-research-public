import SpielmanPNormalUpperRecurrence
open Finset
open scoped NNReal
namespace PNormalUpper
noncomputable section

lemma norm_sq_le_power_add (p:ℝ)(hp:2≤p)(x:ℝ):
    ‖x‖₊^2≤1+power p x := by
  by_cases hx:‖x‖₊≤1
  · exact (pow_le_one₀ (zero_le _) hx).trans (by simp)
  · have he:‖x‖₊^(2:ℝ) ≤ ‖x‖₊^p :=
      NNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hp
    rw [show (2:ℝ)=(2:ℕ) by norm_num,NNReal.rpow_natCast] at he
    exact he.trans (by unfold power;simp)

lemma entry_product (p:ℝ)(hp:2≤p)(x y:ℝ):
    ‖x‖₊*‖y‖₊≤1+power p x+power p y := by
  have h1:=norm_sq_le_power_add p hp x
  have h2:=norm_sq_le_power_add p hp y
  exact_mod_cast (show (↑‖x‖₊:ℝ)*(↑‖y‖₊:ℝ)≤1+(↑(power p x):ℝ)+(↑(power p y):ℝ) by
    have h1R : (↑‖x‖₊:ℝ)^2≤1+(↑(power p x):ℝ):=by exact_mod_cast h1
    have h2R : (↑‖y‖₊:ℝ)^2≤1+(↑(power p y):ℝ):=by exact_mod_cast h2
    nlinarith [sq_nonneg ((↑‖x‖₊:ℝ)-(↑‖y‖₊:ℝ)),(power p x).coe_nonneg,(power p y).coe_nonneg])

def maxRowSum {n:ℕ}(A:Fin n→Fin n→ℝ):ℝ≥0 :=
  univ.sup (fun i=>∑ j:Fin n,‖A i j‖₊)

theorem row_norm_product {n:ℕ}(hn:0<n)(p:ℝ)(hp:2≤p)
    (L U:Fin n→Fin n→ℝ):
    maxRowSum L*maxRowSum U≤(n:ℝ≥0)*((n:ℝ≥0)+energy p L univ univ+energy p U univ univ) := by
  have hNE:(univ:Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨i,hi,heL⟩:=exists_mem_eq_sup univ hNE (fun i=>∑ j:Fin n,‖L i j‖₊)
  obtain ⟨j,hj,heU⟩:=exists_mem_eq_sup univ hNE (fun j=>∑ k:Fin n,‖U j k‖₊)
  have hL:rowEnergy p L i univ≤energy p L univ univ := by
    unfold energy
    exact single_le_sum (f:=fun r=>rowEnergy p L r univ) (fun _ _=>zero_le _) hi
  have hU:rowEnergy p U j univ≤energy p U univ univ := by
    unfold energy
    exact single_le_sum (f:=fun r=>rowEnergy p U r univ) (fun _ _=>zero_le _) hj
  have hML : maxRowSum L=∑ k:Fin n,‖L i k‖₊ := by simpa only [maxRowSum] using heL
  have hMU : maxRowSum U=∑ k:Fin n,‖U j k‖₊ := by simpa only [maxRowSum] using heU
  rw [hML,hMU]
  calc
    _=∑ r:Fin n,∑ s:Fin n,‖L i r‖₊*‖U j s‖₊ := by rw [Finset.sum_mul];simp_rw [Finset.mul_sum]
    _≤∑ r:Fin n,∑ s:Fin n,(1+power p (L i r)+power p (U j s)) :=
      sum_le_sum (fun r _=>sum_le_sum (fun s _=>entry_product p hp _ _))
    _=(n:ℝ≥0)*((n:ℝ≥0)+rowEnergy p L i univ+rowEnergy p U j univ):=by
      simp [rowEnergy,Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul,Finset.mul_sum]
      simp_rw [←Finset.mul_sum]
      ring
    _≤_:=mul_le_mul_left' (add_le_add (add_le_add le_rfl hL) hU) _

theorem normalized_input_energy {n:ℕ}(p:ℝ)(hp:0≤p)(A:Fin n→Fin n→ℝ)
    (hA:maxRowSum A≤1):energy p A univ univ≤(n:ℝ≥0)^2 := by
  have he (i j:Fin n):‖A i j‖₊≤1 := by
    have h1:‖A i j‖₊≤∑ k:Fin n,‖A i k‖₊ :=single_le_sum (f:=fun k:Fin n=>‖A i k‖₊) (fun _ _=>zero_le _) (mem_univ j)
    have h2:(∑ k:Fin n,‖A i k‖₊)≤maxRowSum A:=le_sup (f:=fun i=>∑ k:Fin n,‖A i k‖₊) (mem_univ i)
    exact h1.trans (h2.trans hA)
  unfold energy rowEnergy
  calc
    _≤∑ i:Fin n,∑ j:Fin n,(1:ℝ≥0):=sum_le_sum (fun i _=>sum_le_sum (fun j _=>NNReal.rpow_le_one (he i j) hp))
    _=_:=by simp [nsmul_eq_mul,pow_two]

/-- Expected conservative row-norm envelope from actual p-normal pivot-path
accumulated p-energy, for input normalized to infinity row norm at most one.
The initial n is the p-energy of the unit diagonal of L. -/
def expectedEnvelope (p:ℝ)(n:ℕ)(A:Fin n→Fin n→ℝ):ℝ≥0 :=
  (n:ℝ≥0)*expected p (fun l u=>(n:ℝ≥0)+l+u) (List.finRange n) A univ univ n 0

theorem expected_envelope_bound (n:ℕ)(p:ℝ)(hp:2≤p)(A:Fin n→Fin n→ℝ)
    (hA:maxRowSum A≤1):
    expectedEnvelope p n A≤(n:ℝ≥0)*(2*n+n^2+n*((2:ℝ≥0)^p)^n*n^2) := by
  unfold expectedEnvelope
  apply mul_le_mul_left'
  have h:=expected_energy_bound p (by linarith) (fun l u=>(n:ℝ≥0)+l+u) n
    (fun _ _=>le_rfl) (List.finRange n) A univ univ n 0
  simp only [List.length_finRange,card_univ,Fintype.card_fin,add_zero] at h
  apply h.trans
  have he:=normalized_input_energy p (by linarith) A hA
  calc
    _≤(n:ℝ≥0)+n+n*n+n*((2:ℝ≥0)^p)^n*n^2:=add_le_add le_rfl (mul_le_mul_left' he _)
    _=_:=by ring

#print axioms row_norm_product
#print axioms expected_envelope_bound
end
end PNormalUpper
