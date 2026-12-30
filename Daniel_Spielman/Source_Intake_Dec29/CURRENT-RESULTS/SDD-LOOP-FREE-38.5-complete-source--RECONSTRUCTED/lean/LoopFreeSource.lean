import LoopFreeInverseError
open Finset Matrix
open scoped BigOperators
namespace LoopFree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The source starts with a one-sided Loewner bound. Nonnegativity
supplies the second side automatically, without a beta recurrence. -/
theorem source_initial_pair (A:Matrix V V ℝ) (d:V→ℝ) (a:ℝ)
    (hd:∀i,0<d i)(hA:∀i j,0≤A i j)(hs:symm A)(hu:upper A d a):
    pair A d a a := by
  refine ⟨hd,hA,hs,hu,?_⟩
  intro x
  have hh := upper_abs A d a hA hu x
  linarith [neg_le_abs (q A x)]

/-- Node diagonal remains positive throughout, no loop restoration or
successive diagonal approximation assumption. -/
theorem actual_source_termination (A:ℕ→Matrix V V ℝ)(d:ℕ→V→ℝ)(ε:ℕ→ℝ)
    (a:ℝ)(ha:0<a)(ha1:a<1)
    (hd:∀i,0<d 0 i)(hA:∀i j,0≤A 0 i j)(hs:symm (A 0))(hu:upper (A 0) (d 0) a)
    (he:∀i,0≤ε i∧ε i≤1/20)
    (hzero:∀i j,A (i+1) j j=0)(hn:∀i j k,0≤A (i+1) j k)(hs':∀i,symm (A (i+1)))
    (happrox:∀i,approx (sqA (A i) (d i)) (A (i+1)) (d i) (d (i+1)) (ε i))
    (K:ℕ)(hK:1/2≤(4/3:ℝ)^K*(1-a)):
    (∀i,pair (A i) (d i) (alphaSeq a ε i) (alphaSeq a ε i)) ∧
    ∃N≤K+2,∀x,(3/4:ℝ)*dq (d N) x≤dq (d N) x-q (A N) x∧
      dq (d N) x-q (A N) x≤(5/4:ℝ)*dq (d N) x := by
  exact chain_to_diagonal A d ε a ha ha1 (source_initial_pair _ _ _ hd hA hs hu)
    he hzero hn hs' happrox K hK

/-- Published local inverse estimate and terminal inverse comparison
are explicit prior interfaces. The one-sided source chain closes the
actual recursive inverse approximation and its numerical error budget. -/
theorem actual_source_inverse (A:ℕ→Matrix V V ℝ)(d:ℕ→V→ℝ)(ε:ℕ→ℝ)
    (a δ β:ℝ)(ha:0<a)(ha1:a<1)(hδ:0≤δ)(hβ:0≤β)
    (hd:∀i,0<d 0 i)(hA:∀i j,0≤A 0 i j)(hs:symm (A 0))(hu:upper (A 0) (d 0) a)
    (he:∀i,0≤ε i∧ε i≤1/20)(heδ:∀i,ε i≤δ)
    (hzero:∀i j,A (i+1) j j=0)(hn:∀i j k,0≤A (i+1) j k)(hs':∀i,symm (A (i+1)))
    (happrox:∀i,approx (sqA (A i) (d i)) (A (i+1)) (d i) (d (i+1)) (ε i))
    (K:ℕ)(hK:1/2≤(4/3:ℝ)^K*(1-a))
    (hlocal:∀i,formApprox (inverseForm (A i) (d i))
       (liftAt A d i (inverseForm (A (i+1)) (d (i+1)))) (ε i))
    (hterminal:∀N,(∀x,(3/4:ℝ)*dq (d N) x≤dq (d N) x-q (A N) x∧
        dq (d N) x-q (A N) x≤(5/4:ℝ)*dq (d N) x)→
      formApprox (inverseForm (A N) (d N)) (diagInvForm (d N)) β):
    ∃N≤K+2, formApprox (inverseForm (A 0) (d 0)) (unroll A d N 0) (errSum ε β N 0) ∧
      errSum ε β N 0 ≤ β+(K+2:ℕ)*δ := by
  obtain ⟨hp,N,hN,hterm⟩:=actual_source_termination A d ε a ha ha1 hd hA hs hu
     he hzero hn hs' happrox K hK
  refine ⟨N,hN, actual_inverse_error A d ε β N (fun i=>(he i).1) hβ
     (fun i=>(hp i).1) (fun i _=>hlocal i) (hterminal N hterm),?_⟩
  exact (errSum_bound ε β δ heδ N 0).trans (by
    gcongr)

#print axioms source_initial_pair
#print axioms actual_source_termination
#print axioms actual_source_inverse
end
end LoopFree
