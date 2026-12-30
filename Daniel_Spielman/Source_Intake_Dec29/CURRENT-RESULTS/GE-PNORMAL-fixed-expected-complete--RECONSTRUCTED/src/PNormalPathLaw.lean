import PNormalEnergyAssembly
import SpielmanPNormalUpperEnvelope
open Finset
open scoped NNReal
noncomputable section
namespace PNormalUpper
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- Actual finite law of chronological pivot row/column sequences. -/
def pathEval (p:ℝ) (F:List (I×J)→ℝ≥0) :
    List J → (I→J→ℝ) → Finset I → Finset J → ℝ≥0
  | [],_,_,_ => F []
  | j::js,A,R,C => ∑ i∈R,weight p A R j i*
      pathEval p (fun ps=>F ((i,j)::ps)) js (schur A i j) (R.erase i) (C.erase j)

theorem legal_length (ps:List (I×J)) (A:I→J→ℝ) (R:Finset I) (C:Finset J)
    (h:Legal ps A R C) : ps.length=C.card := by
  induction ps generalizing A R C with
  | nil => obtain ⟨_,hC⟩:=h; simp [hC]
  | cons ij ps ih =>
    obtain ⟨hi,hj,hn,ht⟩:=h
    rw [List.length_cons,ih _ _ _ ht,card_erase_add_one hj]

theorem pathEval_mono_legal (p:ℝ) (hp:0<p) (F G:List (I×J)→ℝ≥0)
    (js:List J) (A:I→J→ℝ) (R:Finset I) (C:Finset J)
    (hjs:js.Nodup) (hC:C=js.toFinset) (hR:R.card=js.length)
    (hFG:∀ ps, Legal ps A R C → F ps≤G ps) :
    pathEval p F js A R C≤pathEval p G js A R C := by
  induction js generalizing F G A R C with
  | nil =>
    change F []≤G []
    apply hFG []
    have hr : R=∅ := card_eq_zero.mp (by simpa using hR)
    have hc : C=∅ := by simpa using hC
    exact ⟨hr,hc⟩
  | cons j js ih =>
    obtain ⟨hjnot,hjnd⟩:=List.nodup_cons.mp hjs
    have hj : j∈C := by simp [hC]
    have hc : C.erase j=js.toFinset := by
      ext k
      simp only [hC,List.toFinset_cons,mem_erase,mem_insert,List.mem_toFinset]
      by_cases hk:k=j
      · subst k; simp [hjnot]
      · simp [hk]
    unfold pathEval
    apply sum_le_sum; intro i hi
    by_cases hz:A i j=0
    · simp [weight,hz,power_zero hp]
    · apply mul_le_mul_left'
      apply ih _ _ _ _ _ hjnd hc
      · have hc' := card_erase_add_one hi
        simp at hR
        omega
      · intro ps hps
        exact hFG _ ⟨hi,hj,hz,hps⟩

theorem pathEval_mul (p:ℝ) (d:ℝ≥0) (F:List (I×J)→ℝ≥0)
    (js:List J) (A:I→J→ℝ) (R:Finset I) (C:Finset J) :
    pathEval p (fun ps=>d*F ps) js A R C=d*pathEval p F js A R C := by
  induction js generalizing F A R C with
  | nil => rfl
  | cons j js ih =>
    unfold pathEval
    rw [mul_sum]
    apply sum_congr rfl; intro i hi
    rw [ih]
    ring

theorem expected_as_paths (p:ℝ) (F:ℝ≥0→ℝ≥0→ℝ≥0)
    (js:List J)(A:I→J→ℝ)(R:Finset I)(C:Finset J)(l u:ℝ≥0):
    expected p F js A R C l u =
      pathEval p (fun ps=>F (l+savedMult p ps A R C) (u+savedRow p ps A R C)) js A R C := by
  induction js generalizing A R C l u with
  | nil => simp [expected,pathEval,savedMult,savedRow]
  | cons j js ih =>
    unfold expected pathEval
    apply sum_congr rfl; intro i hi
    rw [ih]
    simp only [savedMult,savedRow,add_assoc]

def expectedActual (p:ℝ)(n:ℕ)(A:Fin n→Fin n→ℝ):ℝ≥0 :=
  pathEval p (fun ps=>maxRowSum (lFactor ps A univ univ)*
      maxRowSum (uFactor ps A univ univ)) (List.finRange n) A univ univ

theorem expected_actual_le_envelope {n:ℕ}(hn:0<n)(p:ℝ)(hp:2≤p)(A:Fin n→Fin n→ℝ):
    expectedActual p n A≤expectedEnvelope p n A := by
  unfold expectedActual expectedEnvelope
  rw [expected_as_paths,←pathEval_mul]
  apply pathEval_mono_legal p (by linarith)
  · exact List.nodup_finRange n
  · ext x; simp
  · simp
  · intro ps hps
    have hlen : ps.length=n := by simpa using legal_length ps A univ univ hps
    have h := row_norm_product hn p hp (lFactor ps A univ univ) (uFactor ps A univ univ)
    rw [l_energy p (by linarith) ps A univ univ hps,
      u_energy p (by linarith) ps A univ univ hps,hlen] at h
    simpa using h

theorem expected_actual_bound {n:ℕ}(hn:0<n)(p:ℝ)(hp:2≤p)(A:Fin n→Fin n→ℝ)
    (hA:maxRowSum A≤1):
    expectedActual p n A≤(n:ℝ≥0)*(2*n+n^2+n*((2:ℝ≥0)^p)^n*n^2) :=
  (expected_actual_le_envelope hn p hp A).trans (expected_envelope_bound n p hp A hA)

#print axioms expected_as_paths
#print axioms expected_actual_le_envelope
#print axioms expected_actual_bound
end PNormalUpper
