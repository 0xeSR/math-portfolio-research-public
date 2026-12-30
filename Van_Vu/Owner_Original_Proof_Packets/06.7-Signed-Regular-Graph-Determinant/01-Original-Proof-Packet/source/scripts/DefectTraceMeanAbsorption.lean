import scripts.DefectActualMesoscopicCompression
/-! Finite annealed step: the conjugated bounded test turns the
conditional discrepancy into a genuine nonnegative square which can
be absorbed, without pointwise concentration of the graph variance. -/
noncomputable section
open scoped BigOperators Classical ComplexConjugate
open Vu.DefectMesoscopicInversionTest
namespace Vu.DefectTraceMeanAbsorption
variable {S:Type*} [Fintype S]
theorem absorb (y t:S→ℂ) (V B:S→ℝ) (α δ L:ℝ) (hδ:0≤δ)
    (hy:∀s,‖y s‖≤δ) (ht:∀s,‖t s-y s‖≤α*V s+6*‖y s‖^2+B s)
    (hstat:‖𝔼 s:S,(star (y s)*t s)‖≤L) (hsmall:6*δ≤1/2):
    (𝔼 s:S,‖y s‖^2)≤2*(L+δ*(α*(𝔼 s:S,V s)+(𝔼 s:S,B s))):=by
  let U:ℝ:=𝔼 s:S,‖y s‖^2
  let A:ℂ:=𝔼 s:S,(star (y s)*t s)
  have hU:0≤U:=Finset.expect_nonneg (fun s _=>sq_nonneg _)
  have hmean:(U:ℂ)=(𝔼 s:S,(star (y s)*y s)):=by
    dsimp only [U];rw [Complex.ofReal_expect];apply Finset.expect_congr rfl;intro s _
    simp only [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
  have he:A-(U:ℂ)=(𝔼 s:S,(star (y s)*(t s-y s))):=by
    rw [hmean];simp only [A,mul_sub,Finset.expect_sub_distrib]
  have hr(s:S):‖star (y s)*(t s-y s)‖≤δ*(α*V s+6*‖y s‖^2+B s):=by
    rw [norm_mul,norm_star];exact mul_le_mul (hy s) (ht s) (norm_nonneg _) hδ
  have hh:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>hr s)
  simp only [←Finset.mul_expect,Finset.expect_add_distrib] at hh
  have hnorm:‖A-(U:ℂ)‖≤δ*(α*(𝔼 s:S,V s)+6*U+(𝔼 s:S,B s)):=by
    rw [he];exact (RCLike.norm_expect_le (K:=ℝ)).trans hh
  have hw:=norm_sub_le A (A-(U:ℂ));rw [sub_sub_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU] at hw
  change ‖A‖≤L at hstat
  change U≤_
  nlinarith only [hstat,hw,hnorm,mul_le_mul_of_nonneg_right hsmall hU]
theorem actual_test (x t:S→ℂ) (V B:S→ℝ) (α δ L:ℝ) (hδ:0≤δ) (hy:∀s,‖test (x s)‖≤δ)
    (hnear:∀s,‖x s-1‖≤1)
    (ht:∀s,‖t s-test (x s)‖≤α*V s+3/2*‖x s-1‖^2+B s)
    (hstat:‖𝔼 s:S,(star (test (x s))*t s)‖≤L) (hsmall:6*δ≤1/2):
    (𝔼 s:S,‖x s-1‖^2)≤8*(L+δ*(α*(𝔼 s:S,V s)+(𝔼 s:S,B s))):=by
  have hn s:=pow_le_pow_left₀ (norm_nonneg _) (near (x s) (hnear s)) 2
  have h₀(s:S):‖x s-1‖^2≤4*‖test (x s)‖^2:=by nlinarith only [hn s]
  have he(s:S):‖t s-test (x s)‖≤α*V s+6*‖test (x s)‖^2+B s:=by linarith only [ht s,h₀ s]
  have h:=absorb (fun s=>test (x s)) t V B α δ L hδ hy he hstat hsmall
  have hh:=Finset.expect_le_expect (s:=Finset.univ) (fun s _=>h₀ s)
  rw [←Finset.mul_expect] at hh;linarith only [hh,h]
#print axioms absorb
#print axioms actual_test
end Vu.DefectTraceMeanAbsorption
