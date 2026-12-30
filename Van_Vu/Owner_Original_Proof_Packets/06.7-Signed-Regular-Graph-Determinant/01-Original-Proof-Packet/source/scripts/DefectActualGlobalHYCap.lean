import scripts.DefectActualOldMarkedCavity
import LocalLaw.PairModelReferenceBounds
/-! Uniform on structural + long-local-law graphs, even at bad marks.
This is essential for paying complement probabilities linearly rather
than producing a naked inverse power of the spectral height. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualSourceRescaling Vu.DefectActualTreeCavityNormalization
  Vu.DefectActualEdgeResolventMoments Vu.DefectActualSpectralLog Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross
namespace Vu.DefectActualGlobalHYCap
variable {N d:ℕ}
theorem raw_uniform (G : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (hd : 3≤d) (η:ℝ) (hη:0<η)
    (l R:ℕ) (hR:4*l+1≤R) (hg:∀o,graphBallExcess G.val o R≤1)
    (ε:ℝ) (he:∀i j,let G':LocalLaw.RegularGraph N d:=G
      ‖G'.G (param d η) i j-G'.P l (param d η) (semicircleRoot (param d η)) i j‖≤ε) (i j:Fin N):
    ‖raw G ((η:ℂ)*Complex.I) i j‖≤(ε+finiteReferenceConstant d)/factor d:=by
  let G':LocalLaw.RegularGraph N d:=G
  have hz : 0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have hp:=G'.pairP_reference_entry_bound hd l R hR (fun o=>(hg o).trans (finiteOmega_positive d hd)) _ hz i j
  have hh:=norm_add_le (G'.G (param d η) i j-G'.P l (param d η) (semicircleRoot (param d η)) i j)
    (G'.P l (param d η) (semicircleRoot (param d η)) i j)
  rw [sub_add_cancel] at hh
  have hw:=hh.trans (add_le_add (he i j) hp)
  have hrw : G'.G (param d η)=(factor d:ℂ) • raw G ((η:ℂ)*Complex.I):=
    source_raw G _ hd (by simpa [Complex.mul_im] using hη)
  rw [hrw,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos d hd)] at hw
  exact (le_div_iff₀ (factor_pos d hd)).mpr (by simpa [mul_comm] using hw)

theorem signal_le (G : Vu.DefectUniformGraphEndpoint.RegularGraph N d) (η B:ℝ)
    (hN : 0<N) (h:∀i:Fin N,‖raw G ((η:ℂ)*Complex.I) i i‖≤B):
    (signal G η).im≤B:=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  change (((raw G ((η:ℂ)*Complex.I)).trace/(N:ℂ))).im≤B
  rw [show (N:ℂ)=((N:ℝ):ℂ) by norm_cast,Complex.div_ofReal_im]
  apply (div_le_iff₀ hn).mpr
  unfold Matrix.trace
  rw [Complex.im_sum]
  refine (Finset.sum_le_sum (fun i _=>(Complex.im_le_norm _).trans (h i))).trans_eq ?_
  simp [mul_comm]
#print axioms raw_uniform
#print axioms signal_le
end Vu.DefectActualGlobalHYCap
