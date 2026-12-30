import Mathlib.Data.Complex.Basic
import ExactConsistentOrbit
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
open scoped BigOperators
namespace MajoranaAffine
noncomputable section

theorem scalar_compression_rank {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (P Q : V→ₗ[ℂ] V) (c : ℂ) (hc : c≠0) (hQ : ∀x,Q (Q x)=Q x)
    (h : ∀x,Q (P (Q x))=c • Q x) :
    Module.finrank ℂ (LinearMap.range Q)≤Module.finrank ℂ (LinearMap.range P) := by
  let f : LinearMap.range Q →ₗ[ℂ] LinearMap.range P :=
    P.rangeRestrict.comp (LinearMap.range Q).subtype
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  intro u v huv
  have hu : Q (u:V)=(u:V) := by
    obtain ⟨x,hx⟩ := u.property
    rw [←hx,hQ]
  have hv : Q (v:V)=(v:V) := by
    obtain ⟨x,hx⟩ := v.property
    rw [←hx,hQ]
  have hp : P (u:V)=P (v:V) := congrArg Subtype.val huv
  have hh : c • (u:V)=c • (v:V) := by
    calc
      _ = Q (P (u:V)) := by simpa only [hu] using (h u).symm
      _ = Q (P (v:V)) := by rw [hp]
      _ = _ := by simpa only [hv] using h v
  apply Subtype.ext
  have hhh := congrArg (fun z : V=>c⁻¹ • z) hh
  simpa only [inv_smul_smul₀ hc] using hhh

theorem syndrome_rank_upper {V I : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Fintype I]
    (P : I→V→ₗ[ℂ] V) (Q : V→ₗ[ℂ] V) (c : I→ℂ) (K : ℕ)
    (hQ : ∀x,Q (Q x)=Q x) (h : ∀i x,Q (P i (Q x))=c i • Q x)
    (hc : ∑i,c i=1) (hK : ∀i,Module.finrank ℂ (LinearMap.range (P i))≤K) :
    Module.finrank ℂ (LinearMap.range Q)≤K := by
  have hex : ∃i,c i≠0 := by
    by_contra! hz
    simp [hz] at hc
  obtain ⟨i,hi⟩ := hex
  exact le_trans (scalar_compression_rank (P i) Q (c i) hi hQ (h i)) (hK i)

theorem core_rate (m : ℕ) : 17*m-m=16*m := by omega

theorem all_informative_rate (m : ℕ) : 34*m-2*m=32*m := by omega

theorem syndrome_rank_arithmetic (N r : ℕ) (hr : r≤N) : (2:ℕ)^r*2^(N-r)=2^N := by
  rw [←pow_add,show r+(N-r)=N by omega]

#print axioms scalar_compression_rank
#print axioms syndrome_rank_upper
#print axioms core_rate
#print axioms all_informative_rate
#print axioms syndrome_rank_arithmetic
end
end MajoranaAffine
