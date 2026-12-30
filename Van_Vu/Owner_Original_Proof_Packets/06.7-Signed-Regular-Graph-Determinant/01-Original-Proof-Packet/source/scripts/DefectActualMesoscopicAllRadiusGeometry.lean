import GeneralizedBulk.LocalLaw.ProvedGeometryInput
import GeneralizedBulk.Graph.PolynomialVariance
/-! The source's fixed-radius HY geometry is strengthened to threshold
zero by paying an explicit small-size constant. This permits actual
degrees and localization radii that grow with N without ever
interchanging a fixed-radius limit with a growing choice. -/
noncomputable section
open GeneralizedBulk MeasureTheory Set GaussianWave.BS GaussianWave.BS.Lower
open scoped BigOperators Classical
open GeneralizedBulk.Graph GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
namespace Vu.DefectActualMesoscopicAllRadiusGeometry
def cutoff(m R:ℕ):ℕ:=2*(4*(m+2)+2*(m+2)^2+2*(2*(R+2)+2))
def cost(m R:ℕ):ℝ:=geometryFailureConstant m R+((cutoff m R:ℕ):ℝ)^(1/2:ℝ)
theorem pos (m R:ℕ):0<cost m R:=by unfold cost geometryFailureConstant;positivity
theorem finite {m N:ℕ}[Nonempty (RegularGraph N (m+2))](R:ℕ)(hn:0<N):
 (regularGraphLaw N (m+2)).real {g|(N:ℝ)^(1/2:ℝ)<badVertexCoverRootCount g (R+1)}≤cost m R*(N:ℝ)^(-(1/2:ℝ)):=by
 have hN:0<(N:ℝ):=by exact_mod_cast hn
 have hrate:0≤(N:ℝ)^(-(1/2:ℝ)):=Real.rpow_nonneg hN.le _
 by_cases hs:cutoff m R≤N*(m+2)
 · apply (geometry_failure_bound R hn hs).trans
   exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hrate
 · letI:=regularGraphLaw_isProbability N (m+2)
   apply measureReal_le_one.trans
   rw [Real.rpow_neg hN.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hN _),one_mul]
   have hsize:N≤cutoff m R:=(Nat.le_mul_of_pos_right N (show 0 < m+2 by omega)).trans (le_of_not_ge hs)
   have hb:((N:ℝ)^(1/2:ℝ))≤((cutoff m R:ℕ):ℝ)^(1/2:ℝ):=Real.rpow_le_rpow hN.le (by exact_mod_cast hsize) (by norm_num)
   exact hb.trans (le_add_of_nonneg_left (by unfold geometryFailureConstant;positivity))
variable {N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
def events(m:ℕ)(D:RegularSpectralData (m+2) N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) (m+2))(R:ℕ):PolynomialGoodEvents P N where
 good:=geometryGood m D R
 measurable_good:=measurableSet_geometryGood m D R
 constant:=cost m R
 constant_pos:=pos m R
 exponent:=1/2
 exponent_pos:=by norm_num
 threshold:=0
 failure_bound:=by
   intro n _
   letI:Nonempty Ω:=ProbabilityMeasure.nonempty (⟨P,inferInstance⟩:ProbabilityMeasure Ω)
   letI:Nonempty (RegularGraph (N n) (m+2)):=⟨D.spectralRegularGraph n (Classical.choice inferInstance)⟩
   let S:Set (RegularGraph (N n) (m+2)):={G|(N n:ℝ)^(1/2:ℝ)<badVertexCoverRootCount G (R+1)}
   have hm:MeasurableSet S:=(Set.to_countable _).measurableSet
   have he:(P (geometryGood m D R n)ᶜ).toReal=(regularGraphLaw (N n) (m+2)).real S:=by
     rw [←hU n,Measure.real,Measure.map_apply (D.measurable_spectralRegularGraph n) hm];congr 2;ext ω
     simp only [S,geometryGood,Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_preimage,not_le]
   apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
   rw [he,ENNReal.toReal_ofReal (mul_nonneg (pos m R).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
   exact finite R (D.size_pos n)
def geometry(m:ℕ)(D:RegularSpectralData (m+2) N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) (m+2)):HYGeometryInput D P where
 events:=events m D P hU
 badRoots R n ω:=geometryBadRoots (D.spectralRegularGraph n ω) R
 bad_count R n _ ω hω:=by rw [geometryBadRoots_card];exact hω
 tree R n _ ω _ root hroot := by
   have hg := geometryGoodRoot (D.spectralRegularGraph n ω) R root hroot
   let b := D.neighbor n ω root 0
   have hb : (D.spectralRegularGraph n ω).val.Adj root b := by
     change D.adjacency n ω root b = 1
     exact (D.neighbor_exact n ω root b).mpr ⟨0,rfl⟩
   exact acyclic_ball_of_goodCover (D.spectralRegularGraph n ω) R root b hb hg
 edgeIso R n _ ω _ root hroot j := by
   have hg := geometryGoodRoot (D.spectralRegularGraph n ω) R root hroot
   have hb : (D.spectralRegularGraph n ω).val.Adj root (D.neighbor n ω root j) := by
     change D.adjacency n ω root (D.neighbor n ω root j) = 1
     exact (D.neighbor_exact n ω root _).mpr ⟨j,rfl⟩
   exact rootedEdgeBallIso_of_goodCover (D.spectralRegularGraph n ω) R root _ hb hg

#print axioms finite
#print axioms events
#print axioms geometry
end Vu.DefectActualMesoscopicAllRadiusGeometry
