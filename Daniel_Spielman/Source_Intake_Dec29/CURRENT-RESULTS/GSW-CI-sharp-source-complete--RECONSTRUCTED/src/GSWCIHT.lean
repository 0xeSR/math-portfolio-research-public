import GSWCIFullExtended
namespace GSWCI
noncomputable section
open Finset
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Ω]

def htCenter (π : ι → ℝ) (s : Ω → Assignment ι) (j : Ω) (y : Observed ι) : ℝ :=
  (∑ i, (if s j i then y i / π i else -y i/(1-π i))) / Fintype.card ι

/-- Exact 50% sharp confidence ceiling for the uniform first-order propensity model,
including an attaining interval centered at the source Horvitz–Thompson estimator. -/
theorem exact_source_HT_confidence (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (h : ∀ i, inclusion w s (i,true) = 1/2) :
    (∀ C : IntervalRule ι Ω, ∃ x, coverage w s C x ≤ 1/2) ∧
    (∀ x, 1/2 ≤ coverage w s (centeredRule (htCenter (fun _ => 1/2) s)) x) := by
  obtain ⟨hu,hl⟩ := exact_uniform_coverage w hw s h
  exact ⟨hu,fun x => (hl x).trans (centered_guarantee w hw s _ x)⟩

theorem source_95_confidence_unbounded (w : Ω → ℝ) (hw : Law w) (s : Ω → Assignment ι)
    (C : ExtendedRule ι Ω) (valid : ∀ x, (95/100:ℝ) ≤ prob w (extCovers C s x))
    (x : Potential ι) :
    (90/100:ℝ) ≤ prob w (fun j => (C j (obs (s j) x)).1 = none) ∧
    (90/100:ℝ) ≤ prob w (fun j => (C j (obs (s j) x)).2 = none) ∧
    (80/100:ℝ) ≤ prob w (fun j => (C j (obs (s j) x)).1 = none ∧
        (C j (obs (s j) x)).2 = none) := by
  obtain ⟨hl,hu,hboth⟩ := actual_extended_confidence w hw s C _ valid x
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms exact_source_HT_confidence
#print axioms source_95_confidence_unbounded
end
end GSWCI
