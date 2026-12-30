import ACSKSecond
namespace ACSK
noncomputable section
/-- Exact prefix declarations copied unchanged from the archived ACSKFinal; obsolete continuation hypotheses are intentionally not imported. -/
def prefixBound (k q:ℕ):ℝ:=(1/(14*(k:ℝ)^4))^q

theorem prefix_product (k q:ℕ):
    (1/(2*(k:ℝ)^2))^q*(1/(7*(k:ℝ)^2))^q=prefixBound k q:=by
  unfold prefixBound
  rw [←mul_pow]
  congr 1
  ring


end
end ACSK
