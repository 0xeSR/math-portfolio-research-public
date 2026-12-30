import DemandProjection
/-! Q5. Projection of approximation guarantees, with the logarithm
measured in the original number of vertices. -/
namespace Gilbert.MulticutTransfer
open Gilbert.DemandGraph Gilbert.DemandProjection Gilbert.Cut Finset Real
open scoped Classical
variable (D : Data)

theorem size (hn : 2 ≤ D.n) (uniq : Function.Injective (fun i => (D.s i,D.t i))) :
    Fintype.card (W D) ≤ D.n^5 := by
  have d := Fintype.card_le_of_injective _ uniq
  simp only [Fintype.card_prod,Fintype.card_fin] at d
  let f := fun p : V D × V D => s(p.1,p.2)
  have onto : Function.Surjective f := by
    intro e
    induction e using Sym2.ind with
    | _ x y => exact ⟨(x,y),rfl⟩
  have b := Fintype.card_le_of_surjective f onto
  have k : m D ≤ D.n * D.n := by
    unfold m
    have t := (card_le_univ D.base.edgeFinset).trans b
    simpa [V] using t
  simp only [W,V,DemandGraph.Copy,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ D.n + (D.n*D.n) * (D.n*D.n+1) := by gcongr
    _ ≤ D.n ^ 5 := by
      have h := Nat.mul_le_mul_right (D.n^4) hn
      have a : D.n^2 ≤ D.n^4 := Nat.pow_le_pow_right (by omega) (by decide)
      have l : D.n + D.n^2 ≤ D.n^4 := by
        nlinarith [Nat.mul_le_mul_right (D.n^2) (show 2 ≤ D.n^2 by nlinarith)]
      nlinarith

def Feasible (io : Bool) (S : Finset (Sym2 (W D))) :=
  if io then IOMRFeasible (graph D) (money D) S else MRFeasible (graph D) (money D) S

theorem transfer (hn : 2 ≤ D.n) (uniq : Function.Injective (fun i => (D.s i,D.t i)))
    (io : Bool) (S : Finset (Sym2 (W D))) (ok : Feasible D io S)
    (C : ℝ) (hc : 0 ≤ C) (q : ℕ)
    (ratio : ∀ T, Feasible D io T →
      (S.card:ℝ) ≤ C*(log (Fintype.card (W D)))^q*T.card) :
    Multicut D (project D S) ∧ ∀ F, Multicut D F →
      ((project D S).card:ℝ) ≤ (C*5^q)*(log D.n)^q*F.card := by
  have r : MRFeasible (graph D) (money D) S := by
    unfold Feasible at ok
    split at ok
    · exact ok.mr
    · exact ok
  obtain ⟨cut,p⟩ := projection D S r
  refine ⟨cut,?_⟩
  intro F h
  have inc := repair_of_cut D F h
  have good : Feasible D io (F.map (embed D)) := by
    unfold Feasible; split
    · exact inc
    · exact inc.mr
  have z := ratio _ good
  rw [card_map] at z
  have low : 1 ≤ (Fintype.card (W D):ℝ) := by
    simp only [W,V,DemandGraph.Copy,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast (show 1 ≤ D.n + D.d*(m D+1) by omega)
  have bound : log (Fintype.card (W D)) ≤ 5 * log D.n := by
    have l := Real.log_le_log (lt_of_lt_of_le zero_lt_one low)
      (show (Fintype.card (W D):ℝ) ≤ (D.n:ℝ)^5 by exact_mod_cast size D hn uniq)
    simpa only [Real.log_pow,Nat.cast_ofNat] using l
  calc
    _ ≤ (S.card:ℝ) := by exact_mod_cast p
    _ ≤ _ := z
    _ ≤ C*(5*log D.n)^q*F.card := by
      have := Real.log_nonneg low
      gcongr
    _ = _ := by rw [mul_pow]; ring

end Gilbert.MulticutTransfer
#print axioms Gilbert.MulticutTransfer.transfer
