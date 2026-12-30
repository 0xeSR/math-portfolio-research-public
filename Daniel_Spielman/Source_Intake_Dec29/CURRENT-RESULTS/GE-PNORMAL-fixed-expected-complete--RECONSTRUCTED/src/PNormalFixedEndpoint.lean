import PNormalNonsingularLaw
import PNormalTerminalBridge
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
open Finset
open scoped NNReal
noncomputable section
namespace PNormalUpper
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem kernelFree_of_schur (A:I→J→ℝ)(R:Finset I)(C:Finset J)(i:I)(j:J)
    (hi:i∈R)(hj:j∈C)(hn:A i j≠0)
    (h:KernelFree (schur A i j) (R.erase i) (C.erase j)):
    KernelFree A R C:=by
  intro x hx k hk
  have hc (r:I)(hr:r∈R.erase i):∑ c∈C.erase j,schur A i j r c*x c=0:=by
    have hfull:(∑ c∈C,schur A i j r c*x c)=0:=by
      unfold schur mult
      simp_rw [sub_mul,mul_assoc]
      rw [sum_sub_distrib,←mul_sum,hx r (mem_of_mem_erase hr),hx i hi]
      ring
    rw [←sum_erase_add C (fun c=>schur A i j r c*x c) hj] at hfull
    have hzero:schur A i j r j=0:=by
      unfold schur mult
      rw [div_mul_cancel₀ _ hn,sub_self]
    simpa [hzero] using hfull
  have hz (c:J)(hc':c∈C.erase j):x c=0:=h x hc c hc'
  by_cases he:k=j
  · subst k
    have hrow:=hx i hi
    rw [←sum_erase_add C (fun c=>A i c*x c) hj] at hrow
    have hzsum:(∑ c∈C.erase j,A i c*x c)=0:=by
      apply sum_eq_zero
      intro c hc
      simp [hz c hc]
    rw [hzsum,zero_add] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hn
  · exact hz k (mem_erase.mpr ⟨he,hk⟩)

theorem kernelFree_mapped {k:ℕ}(A:I→J→ℝ)(f:Fin k↪I)(g:Fin k↪J)
    (h:KernelFree (restrict A f g) univ univ):
    KernelFree A (univ.map f) (univ.map g):=by
  intro x hx j hj
  obtain ⟨j',_,rfl⟩:=mem_map.mp hj
  apply h (fun c=>x (g c)) _ j' (mem_univ j')
  intro i _
  have hi:=hx (f i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [sum_map] at hi
  exact hi

theorem carrier_kernelFree (k:ℕ)(z v y:ℝ)(hz:z≠0)(hv:v≠0)(hy:y≠0):
    KernelFree (PNormal.state k z v y) univ univ:=by
  induction k generalizing v y with
  | zero=>
    intro x hx j _
    have hj:j=0:=by apply Fin.ext; have hh:=j.isLt; simp at hh; omega
    subst j
    have h:=hx 0 (mem_univ _)
    rw [Fin.sum_univ_one] at h
    simp [PNormal.state] at h
    exact h.resolve_left hy
  | succ k ih=>
    apply kernelFree_of_schur _ _ _ 0 0 (mem_univ _) (mem_univ _) (by simpa [PNormal.carrier_pivot] using hv)
    rw [show (univ:Finset (Fin (k+2))).erase 0=univ.map (0:Fin (k+2)).succAboveEmb by
      rw [Fin.univ_succAbove k.succ 0,Finset.erase_cons]]
    apply kernelFree_mapped
    have he : restrict (schur (PNormal.state (k+1) z v y) 0 0)
        (0:Fin (k+2)).succAboveEmb (0:Fin (k+2)).succAboveEmb=PNormal.state k z z (-y/v):=by
      rw [←PNormal.carrier_schur_exact k z v y]
      rfl
    rw [he]
    exact ih z (-y/v) hz (div_ne_zero (neg_ne_zero.mpr hy) hv)

theorem carrier_nonsingular (k:ℕ)(z v y:ℝ)(hz:z≠0)(hv:v≠0)(hy:y≠0):
    Matrix.det (PNormal.state k z v y :Matrix (Fin (k+1)) (Fin (k+1)) ℝ)≠0:=by
  intro hdet
  obtain ⟨x,hx,hzero⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hx
  funext j
  apply carrier_kernelFree k z v y hz hv hy x _ j (mem_univ j)
  intro i _
  simpa [Matrix.mulVec,dotProduct] using congrFun hzero i

lemma carrier_terminal_actual (p:ℝ)(hp:0<p)(k:ℕ)(z v y:ℝ)(hz:z≠0)(hv:v≠0)(hy:y≠0):
    PNormal.finalMean p z k v y≤(↑(expectedActual p (k+1) (PNormal.state k z v y)):ℝ):=by
  have h := terminal_carrier_exact p hp z hz k v y hv hy (PNormal.state k z v y)
    (Function.Embedding.refl _) (Function.Embedding.refl _) rfl
  have hlist : (List.finRange (k+1)).map (Function.Embedding.refl (Fin (k+1)))=List.finRange (k+1):=by
    change List.map id _ = _
    exact List.map_id _
  rw [hlist,Finset.map_refl] at h
  rw [←h]
  exact_mod_cast terminal_le_actual (by omega) p hp (PNormal.state k z v y)

lemma carrier_rowNorm_le_two (k:ℕ)(z:ℝ)(hz:0≤z)(hz1:z≤1):
    maxRowSum (PNormal.state k z z 1)≤2:=by
  cases k with
  | zero => simp [maxRowSum,PNormal.state]
  | succ k =>
    unfold maxRowSum
    have hNE : (univ:Finset (Fin (k+2))).Nonempty := ⟨0,mem_univ _⟩
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup univ hNE
      (fun i=>∑ j:Fin (k+2),‖PNormal.state (k+1) z z 1 i j‖₊)
    have hrow : (∑ j:Fin (k+2),‖PNormal.state (k+1) z z 1 i j‖₊) ≤ 2 := by
      apply NNReal.coe_le_coe.mp
      push_cast
      simpa [Real.norm_eq_abs] using PNormal.initial_row_bound k z hz hz1 i
    exact he.le.trans hrow

lemma full_positive_norm_of_det_ne_zero {n:ℕ}(hn:0<n)(A:Fin n→Fin n→ℝ)
    (hA:Matrix.det (A:Matrix (Fin n) (Fin n) ℝ)≠0):0<maxRowSum A:=by
  by_contra! hh
  have hz: maxRowSum A=0:=le_antisymm hh (zero_le _)
  have he (i j:Fin n):A i j=0:=by
    have h:=entry_le_maxRowSum A i j
    rw [hz] at h
    exact nnnorm_eq_zero.mp (le_antisymm h (zero_le _))
  have hzero:(A:Matrix (Fin n) (Fin n) ℝ)=0:=by ext i j; exact he i j
  rw [hzero] at hA
  exact hA (Matrix.det_zero ⟨⟨0,hn⟩⟩)

theorem fixed_p_expected_exponential_lower (p:ℝ)(hp:0<p):
    ∃ (z W:ℝ)(N:ℕ),0<z∧z<1∧1<W∧0<N∧∀ k:ℕ,
      let n:=k*N+1
      let A:=PNormal.state (k*N) z z 1
      Matrix.det (A:Matrix (Fin n) (Fin n) ℝ)≠0 ∧
      W^k/2≤(↑(expectedGrowth p n A):ℝ):=by
  obtain ⟨z,W,N,hz,hz1,hW,hN,hmean⟩:=PNormal.actual_exponential p hp
  refine ⟨z,W,N,hz,hz1,hW,hN,?_⟩
  intro k
  dsimp
  have hdet:=carrier_nonsingular (k*N) z z 1 hz.ne' hz.ne' one_ne_zero
  refine ⟨hdet,?_⟩
  have hnorm:=full_positive_norm_of_det_ne_zero (by omega) _ hdet
  have htwo:=carrier_rowNorm_le_two (k*N) z hz.le hz1.le
  have he:= (hmean k).trans (carrier_terminal_actual p hp (k*N) z z 1 hz.ne' hz.ne' one_ne_zero)
  unfold expectedGrowth
  rw [NNReal.coe_div]
  have hnr : (0:ℝ)<↑(maxRowSum (PNormal.state (k*N) z z 1)):=by exact_mod_cast hnorm
  have htR : (↑(maxRowSum (PNormal.state (k*N) z z 1)):ℝ)≤2:=by exact_mod_cast htwo
  apply (le_div_iff₀ hnr).mpr
  have hWk : 0≤W^k:=pow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_left htR (show 0≤W^k/2 by positivity)]

theorem fixed_p_expected_exponential_lower_all (p:ℝ)(hp:0<p):
    ∃ (z W:ℝ)(N:ℕ),0<z∧z<1∧1<W∧0<N∧∀ m:ℕ,
      let n:=m+1
      let A:=PNormal.state m z z 1
      Matrix.det (A:Matrix (Fin n) (Fin n) ℝ)≠0 ∧
      W^(m/N)/2≤(↑(expectedGrowth p n A):ℝ):=by
  obtain ⟨u,W,N,hu,hW,hN,hm⟩:=PNormal.exponential_mean p hp
  let z:=Real.exp (-u)
  have hz:0<z:=Real.exp_pos _
  have hz1:z<1:=by dsimp [z];rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨z,W,N,hz,hz1,hW,hN,?_⟩
  intro m
  dsimp
  have hm' := (hm (m/N)).trans (PNormal.mean_mono p u hu.le 1 (Nat.div_mul_le_self m N))
  have hf:=PNormal.finalMean_eq p u m 1 z 1 (by simp [z,abs_of_pos hz])
  have he : W^(m/N)≤PNormal.finalMean p z m z 1 := by
    simpa [z,hf,abs_one] using hm'
  have hdet:=carrier_nonsingular m z z 1 hz.ne' hz.ne' one_ne_zero
  refine ⟨hdet,?_⟩
  have hnorm:=full_positive_norm_of_det_ne_zero (by omega) _ hdet
  have htwo:=carrier_rowNorm_le_two m z hz.le hz1.le
  have he:=he.trans (carrier_terminal_actual p hp m z z 1 hz.ne' hz.ne' one_ne_zero)
  unfold expectedGrowth
  rw [NNReal.coe_div]
  have hnr : (0:ℝ)<↑(maxRowSum (PNormal.state m z z 1)):=by exact_mod_cast hnorm
  have htR : (↑(maxRowSum (PNormal.state m z z 1)):ℝ)≤2:=by exact_mod_cast htwo
  apply (le_div_iff₀ hnr).mpr
  have hWk : 0≤W^(m/N):=pow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_left htR (show 0≤W^(m/N)/2 by positivity)]

#print axioms fixed_p_expected_exponential_lower_all
#print axioms carrier_nonsingular
#print axioms fixed_p_expected_exponential_lower
end PNormalUpper
