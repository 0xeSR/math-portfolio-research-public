import LPSourceTail
import SpielmanISMPDegenerateSource
namespace LPLine
open Set Finset
open scoped ENNReal
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

/-- Literal boundedness of the primal objective on its nonempty feasible set. -/
def feasibleBounded (d:Data I J) := (feasible d.1 d.2.1).Nonempty ∧ BddAbove (dot d.2.2 '' feasible d.1 d.2.1)

theorem feasible_transport (d:Data I J) (x:ISMPDegenerateRound.X I) :
    ISMPDegenerateRound.sourceFeasible d.1 d.2.1 x ↔ WithLp.ofLp x∈feasible d.1 d.2.1 := by
  constructor
  · intro h; rintro (i|j)
    · exact h.2 i
    · exact sub_nonneg.mpr (h.1 j)
  · intro h; exact ⟨fun j=>sub_nonneg.mp (h (Sum.inr j)),fun i=>h (Sum.inl i)⟩

theorem bounded_iff_cert (d:Data I J) : feasibleBounded d ↔ ∃ x y,cert d x y := by
  constructor
  · rintro ⟨⟨x₀,hx₀⟩,hb⟩
    let A := ISMPDegenerateRound.sourceRows d.1
    let b : ISMPDegenerateRound.Y (J⊕I) := ISMPDegenerateRound.sourceRhs d.2.1
    let c := ISMPDegenerateRound.sourceObjective d.2.2
    have hf : ∃x,ISMPDegenerateRound.feasible A b x := ⟨WithLp.toLp 2 x₀,(ISMPDegenerateRound.source_feasible_iff _ _ _).mpr ((feasible_transport _ _).mpr hx₀)⟩
    have hval : BddAbove (ISMPDegenerateRound.values A b c) := by
      obtain ⟨u,hu⟩ := hb
      refine ⟨u,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact hu ⟨WithLp.ofLp x,(feasible_transport _ _).mp ((ISMPDegenerateRound.source_feasible_iff _ _ _).mp hx),rfl⟩
    obtain ⟨x,hx,_,hopt⟩ := ISMPDegenerateRound.feasible_bounded_attains A b c hf hval
    obtain ⟨w,hw,hstat,hgap⟩ := ISMPDegenerateRound.dual_witness_from_optimum A b c x hx hopt
    refine ⟨WithLp.ofLp x,fun j=>w (.inl j),(feasible_transport _ _).mp ((ISMPDegenerateRound.source_feasible_iff _ _ _).mp hx),⟨fun j=>hw (.inl j),?_⟩,?_⟩
    · intro j
      let u : ISMPDegenerateRound.X I := EuclideanSpace.single j 1
      have h := hstat u
      change (∑k,d.2.2 k*u k)=∑i,w i*A u i at h
      rw [Fintype.sum_sum_type] at h
      change _=(∑i,w (.inl i)*(∑k,d.1 i k*u k))+∑k,w (.inr k)*(-u k) at h
      simp [u,EuclideanSpace.single_apply,Finset.sum_ite_eq',mul_comm] at h
      change 0≤∑i,d.1 i j*w (.inl i)-d.2.2 j
      simp_rw [mul_comm (d.1 _ j)]
      linarith [hw (.inr j)]
    · change (∑j,d.2.2 j*x j)=∑i,d.2.1 i*w (.inl i)
      change _=∑i,w i*b i at hgap
      rw [Fintype.sum_sum_type] at hgap
      simpa [b,ISMPDegenerateRound.sourceRhs,c,ISMPDegenerateRound.sourceObjective,mul_comm] using hgap
  · rintro ⟨x,y,hc⟩
    refine ⟨⟨x,hc.1⟩,dot d.2.1 y,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact weak_dual _ _ _ hz hc.2.1

theorem delta_infinite_outside_source_status {d:Data I J} (hn:¬feasibleBounded d) : sourceDelta d=⊤ :=
  delta_top_noCert fun hc => hn ((bounded_iff_cert d).mpr hc)

#print axioms bounded_iff_cert
#print axioms delta_infinite_outside_source_status
end
end LPLine
