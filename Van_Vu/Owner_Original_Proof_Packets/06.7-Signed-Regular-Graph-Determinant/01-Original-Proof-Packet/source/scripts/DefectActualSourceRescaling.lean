import scripts.DefectActualHolomorphicTrace
import LocalLaw.GraphModel
/-! Raw determinant coordinates vs the pinned HY normalized adjacency
and its Green function, including complex disk points, not just the
central imaginary axis. -/
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualHolomorphicTrace Vu.DefectActualSpectralLog
  Vu.DefectActualWeightedCross Vu.DefectActualSimpleSwitchRatio
  Vu.DefectActualCovarianceTraces Vu.DefectUniformGraphEndpoint
namespace Vu.DefectActualSourceRescaling
variable {N d : ℕ}
def factor (d : ℕ):ℝ:=Real.sqrt ((d:ℝ)-1)
def raw (g : RegularGraph N d) (z : ℂ):Matrix (Fin N) (Fin N) ℂ:=
  LocalLaw.green (g.val.adjMatrix ℂ) z

theorem source_raw (g : RegularGraph N d) (z : ℂ) (hd : 3≤d) (hz : 0<z.im) :
    (LocalLaw.RegularGraph.G (N:=N) (d:=d) g (z/(factor d:ℂ)))=
       (factor d:ℂ) • raw g z := by
  let M:=LocalLaw.spectralMatrix (g.val.adjMatrix ℂ) z
  have hc : factor d≠0:=by
    have h : (1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
    exact Real.sqrt_ne_zero'.mpr (by linarith)
  have hc' : (factor d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hc
  have hu : IsUnit M.det:=(Matrix.isUnit_iff_isUnit_det _).mp
    (LocalLaw.spectralMatrix_isUnit _ (shifted_adjacency_hermitian g) z hz)
  have hm : LocalLaw.spectralMatrix (LocalLaw.RegularGraph.H (N:=N) (d:=d) g) (z/(factor d:ℂ))=
      (factor d:ℂ)⁻¹ • M := by
    unfold M LocalLaw.RegularGraph.H LocalLaw.normalizedAdjacency LocalLaw.spectralMatrix
    simp only [Complex.ofReal_inv,smul_sub,smul_smul]
    rw [div_eq_inv_mul]
    rfl
  unfold LocalLaw.RegularGraph.G LocalLaw.green raw
  rw [hm]
  apply Matrix.inv_eq_right_inv
  change ((factor d:ℂ)⁻¹ • M)*((factor d:ℂ) • M⁻¹)=1
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc',one_smul]
  exact Matrix.mul_nonsing_inv _ hu

theorem source_imaginary (g : RegularGraph N d) (η : ℝ) (hd : 3≤d) (hη : 0<η) :
    LocalLaw.RegularGraph.G (N:=N) (d:=d) g ((Z η)/(factor d:ℂ))=
      (factor d:ℂ) • resolvent g η :=
  source_raw g (Z η) hd (by simpa [Z,Complex.mul_im] using hη)

theorem source_trace (g : RegularGraph N d) (η : ℝ) (hd : 3≤d) (hη : 0<η) :
    (LocalLaw.RegularGraph.G (N:=N) (d:=d) g ((Z η)/(factor d:ℂ))).trace/(N:ℂ)=
      (factor d:ℂ)*((resolvent g η).trace/(N:ℂ)) := by
  rw [source_imaginary g η hd hη,Matrix.trace_smul,smul_eq_mul]
  ring
#print axioms source_raw
#print axioms source_imaginary
#print axioms source_trace
end Vu.DefectActualSourceRescaling
