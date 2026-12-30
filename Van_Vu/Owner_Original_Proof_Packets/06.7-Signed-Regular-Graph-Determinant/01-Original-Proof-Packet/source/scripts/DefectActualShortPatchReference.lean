import LocalLaw.ReferenceRadiusComparison
import LocalLaw.TreeReferenceKernel
import LocalLaw.OutsideBallReferenceRows
import scripts.DefectActualSourceRescaling
/-! Exact trunk from the long-duration native HY pair reference to
the short acyclic (possibly disconnected) patch used by the old
four-terminal caps. No independent estimate on a unicyclic covering
tree or empirical graph symmetry is assumed. -/
noncomputable section
open LocalLaw
open scoped BigOperators Classical
namespace Vu.DefectActualShortPatchReference
variable {N d : ℕ}
def model (g : LocalLaw.RegularGraph N d) (z : ℂ) (r : ℕ) (i j : Fin N):ℂ:=
  forestKernelColumn (pairBallGraph g.graph i j r) (pairBallRight g.graph i j r)
    (kestenMcKayTransform d (semicircleRoot z) z) (-(semicircleRoot z)*treeEdgeWeight d)
    (pairBallLeft g.graph i j r)

theorem raw_reference_gap (g : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (r l R : ℕ) (hr : r≤l) (hR : 4*l+1≤R) (hg : ∀o,graphBallExcess g.graph o R≤finiteOmega d)
    (i j : Fin N) (ht : (pairBallGraph g.graph i j r).IsAcyclic) (ε : ℝ)
    (he : ‖g.G z i j-g.P l z (semicircleRoot z) i j‖≤ε) :
    ‖g.G z i j-model g z r i j‖≤ε+referenceRadiusConstant d*physicalTransfer d z^(2*r):=by
  have hm:=g.P_kernel_of_acyclic hd r z (semicircleRoot z)
    (semicircleRoot_equation z) hz (semicircleRoot_im_pos hz).le i j ht
  change g.P r z (semicircleRoot z) i j=model g z r i j at hm
  rw [←hm]
  have hr0:=g.pairP_reference_radius_comparison hd r l R hr hR hg z hz i j
  exact (dist_triangle (g.G z i j) (g.P l z (semicircleRoot z) i j) (g.P r z (semicircleRoot z) i j)).trans (add_le_add he hr0)

theorem degree_tail (g : LocalLaw.RegularGraph N d) (hd : 3≤d) (z : ℂ) (hz : 0<z.im)
    (r l R : ℕ) (hr : r≤l) (hR : 4*l+1≤R) (hg : ∀o,graphBallExcess g.graph o R≤1)
    (i j : Fin N) (ht : (pairBallGraph g.graph i j r).IsAcyclic) (ε : ℝ)
    (he : ‖g.G z i j-g.P l z (semicircleRoot z) i j‖≤ε) :
    ‖g.G z i j-model g z r i j‖≤ε+|referenceRadiusConstant d| * ((d:ℝ)-1)⁻¹^r:=by
  have hh:=raw_reference_gap g hd z hz r l R hr hR (fun o=>(hg o).trans (finiteOmega_positive d hd)) i j ht ε he
  have ht0 : 0≤physicalTransfer d z:=by unfold physicalTransfer;positivity
  have hp:=pow_le_pow_left₀ ht0 (physicalTransfer_le_critical d z) (2*r)
  have hdR : (3:ℝ)≤d:=by exact_mod_cast hd
  have hs : ((Real.sqrt ((d:ℝ)-1))⁻¹)^(2*r)=((d:ℝ)-1)⁻¹^r:=by
    rw [pow_mul,inv_pow,Real.sq_sqrt (by linarith)]
  rw [hs] at hp
  exact hh.trans (add_le_add_left ((mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht0 _)).trans
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))) ε)
#print axioms raw_reference_gap
#print axioms degree_tail
end Vu.DefectActualShortPatchReference
