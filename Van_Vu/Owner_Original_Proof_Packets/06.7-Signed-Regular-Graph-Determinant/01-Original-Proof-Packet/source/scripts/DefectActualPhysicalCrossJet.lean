import scripts.DefectActualChartLogCap
import scripts.DefectActualCrossRows
/-! Physical accepted two-edge deletion: squared jet remainder is E² times the genuine cross energy. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPairedEntryCap
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
 Vu.DefectActualMarkedStarGeometry Vu.DefectActualDeletedPairComparison Vu.DefectActualRestrictedTraceTest
 Vu.DefectMesoscopicInversionTest Vu.DefectMesoscopicQuadraticCenter Vu.DefectActualMeanBondPolynomial
open Vu.DefectActualTraceMovedCap
open Vu.DefectActualManyEdgeCompletion Vu.DefectActualVariableRemoteBlocks
namespace Vu.DefectActualPhysicalCrossJet
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem actual (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R) (i k:Bool):
  let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
  let E:=err d r η (error a C d N l (param d η));let G:=graphOf s;let f:=v₂ s;let z:=(η:ℂ)*Complex.I
  let h:=g d η;let Q:=box f (raw G z);let V:=Q-cutBase Q
  0≤E→8*(Fintype.card (I 2):ℝ)*E≤1→ guard (admiss R r P) s→
  ‖deletedGreen η (deleted s) (f (0,i)) (f (1,k))-
     Vu.DefectActualCrossRows.rowTransform h i k (fun u v=>raw G z (f (0,u)) (f (1,v)))‖^2≤
      Vu.DefectActualFixedRemoteJet.coeff 2*E^2*(∑a,∑b,‖V a b‖^2):=by
  intro P E G f z h Q V hE hsmall hh
  have hg:=hh.2.1.1;have hp:=hh.2.1.2.2
  have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
  have trees(i:I 2):(graphBall (graphOf s).val (v₂ s i) (r+1)).IsTree:=by
    apply tree_move _ _ _ _ (step s i)
    change (graphBall (graphOf s).val (if i.1=0 then Vu.DefectActualRegularSwitchLaw.a s else c s) (r+2)).IsTree
    rcases i with ⟨u,k⟩;fin_cases u
    · exact hp.1
    · exact hp.2.1
  let Q₀:Block:=fun i j=>raw G ((η:ℂ)*Complex.I) (v₂ s i) (v₂ s j)
  have hK:∀i j,‖Q₀ i j-K₀ (center d η) (g d η) i j‖≤E:=actual_old G hd η hη (v₂ s) r l R hr hR hg trees (mates s) (different s r hp) _
    (fun i j=>literal_pairs _ hd a C l _ hz hh.2.1.2.1 _ _)
  have hz':0<z.im:=by simpa [z,Complex.mul_im] using hη
  have hfull:=Vu.DefectActualFixedRemoteJet.actual (G.val.adjMatrix ℂ) (Vu.DefectActualSpectralLog.shifted_adjacency_hermitian G) z hz' f (center d η) h E (cavity_norm d η hd hη) (center_law d η hd hη) hE hsmall hK (0,i) (1,k)
  have hdg:(G.val.adjMatrix ℂ)-edges f=(deleted s).adjMatrix ℂ:=by
    rw [Vu.DefectActualFourTerminalFactor.deleted_adj s hh.1]
    exact congrArg (fun M=>(graphOf s).val.adjMatrix ℂ-M) (bond_two s)
  have he:=Vu.DefectActualCrossRows.finite_residual (G.val.adjMatrix ℂ) z f h (0:Fin 2) 1 (by decide) i k
  rw [hdg] at he
  exact he.trans_le hfull
#print axioms actual
end Vu.DefectActualPhysicalCrossJet
