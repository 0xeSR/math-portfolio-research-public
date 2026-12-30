import scripts.DefectActualHYGeometryTransfer
import LocalLaw.SourceTheorem42
/-! Staged only: run after the full pinned HY 4.2 target was rebuilt. -/
noncomputable section
open Filter LocalLaw Vu.DefectActualHYGeometryTransfer
open scoped BigOperators Classical
namespace Vu.DefectActualSourceHYCap
theorem actual_HY_geometry (d D : ℕ) (a b c β : ℝ) (hd : 3≤d)
    (ha : 12≤a) (hb : 25*a≤b) (hc : 0<c) (hc1 : c<1) (hβ : 0<β) (hβc : β≤c/32) :
    ∀ᶠ N : ℕ in atTop, Nonempty (LocalLaw.RegularGraph N d)→
      mass (fun g : LocalLaw.RegularGraph N d=>Ω (logarithmicRadius (c/4) d N) g ∧
        ¬∀ z:ℂ,0<z.im → Real.log (N:ℝ)^b/(N:ℝ)≤z.im →
          RealSourceLocalLawAt (by omega) a (logarithmicRadius β d N) (sourceUniformLawConstant d) z g)≤
        2/(N:ℝ)^D :=
  eventual_transfer d D (finiteOmega d) c hd (finiteOmega_positive d hd) hc _
    (source_theorem_4_2 d a b c β hd ha hb hc hc1 hβ hβc D)
#print axioms actual_HY_geometry
end Vu.DefectActualSourceHYCap
