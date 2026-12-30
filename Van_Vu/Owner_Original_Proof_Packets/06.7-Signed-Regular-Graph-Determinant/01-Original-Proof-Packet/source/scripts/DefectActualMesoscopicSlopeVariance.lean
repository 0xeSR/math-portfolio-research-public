import scripts.DefectActualMesoscopicSlopeBounds
/-! Actual finite total scaled-slope variance from sharp bulk,
finite tree locality, and an exponentially damped far tail. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicLocalPolynomial Vu.DefectActualMesoscopicFilteredExpansion
open Vu.DefectActualMesoscopicOuterFilter Vu.DefectActualMesoscopicAllRadiusGeometry
open Vu.DefectActualMesoscopicHeightMultiplier Vu.DefectActualMesoscopicSlopeExpansion Vu.DefectActualMesoscopicSlopeBounds
open Vu.DefectActualMesoscopicFilteredVariance
namespace Vu.DefectActualMesoscopicSlopeVariance
variable {N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
set_option maxHeartbeats 1400000 in
theorem estimate {m:ℕ}(D:RegularSpectralData (m+2) N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) (m+2))
 (n:ℕ)(ω:Ω)(M:ℕ)(l η a:ℝ)(ha:0<a)(hl:a<l)(hdeg:((m+2:ℕ):ℝ)≤l)(hη:0<η)(hη₁:η≤1)(hM:(M:ℝ)*η^2≤1)
 (hg:ω∈geometryGood m D (2*M+1) n)(i j:Fin 4)(v:ℝ)
 (hb:(∫s,‖near D n ω M l η a i j s‖^2 ∂uniformOrientedProposals (N n) (m+2))≤v):
 (∫s,‖ctr D n ω (fun x=>full x η) i j s‖^2 ∂uniformOrientedProposals (N n) (m+2))≤
 4*(32*(B M l)^2*(2*(N n:ℝ)^(1/2:ℝ)/(N n:ℝ)+4*(regularBallBound (m+2) (2*M+1):ℝ)/(N n:ℝ))+9*v+(6*((decay l a)^M/a))^2):=by
 let μ:=uniformOrientedProposals (N n) (m+2)
 letI:=uniformOrientedProposals_isProbability (N n) (m+2) (D.size_pos n) (by omega)
 letI:Nonempty (Fin (N n)×Fin (m+2)):=⟨⟨⟨0,D.size_pos n⟩,⟨0,by omega⟩⟩⟩
 let f:=pc D n ω (P₁ M l η) i j;let g:=pc D n ω (P₂ M l η) i j
 let h:=fun s=>(3:ℂ)*near D n ω M l η a i j s;let k:=ctr D n ω (remote M l η a) i j
 have hl₁:1≤l:=by
   have hx:1≤((m+2:ℕ):ℝ):=by exact_mod_cast (show 1 ≤ m + 2 by omega)
   exact hx.trans hdeg
 have hbd(x:ℝ)(hx:|x|≤((m+2:ℕ):ℝ)):=caps M l η x hl₁ hη.le hη₁ (hx.trans hdeg)
 have hB:0≤B M l:=by unfold B;positivity
 have hf:=local_variance D P hU n ω (2*M+1) hg (P₁ M l η) (degrees M l η).1 (B M l) hB (fun x hx=>(hbd x hx).1) i j
 have hG:=local_variance D P hU n ω (2*M+1) hg (P₂ M l η) (degrees M l η).2 (B M l) hB (fun x hx=>(hbd x hx).2) i j
 let C:=6*((decay l a)^M/a)
 have hk(s):‖k s‖^2≤C^2:=pow_le_pow_left₀ (norm_nonneg _) (remote_cap D n ω (by omega) M l η a ha hl hl₁ hdeg hη hM i j s) _
 have hsum(s):‖f s+Complex.I*g s+h s+k s‖^2≤4*(‖f s‖^2+‖g s‖^2+‖h s‖^2+C^2):=(four _ _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hk s) _) (by norm_num))
 simp_rw [Vu.DefectActualMesoscopicSlopeExpansion.actual D n ω M l η a (ha.trans hl) hη (by omega) i j]
 apply (integral_mono (μ:=μ) (integrable_finiteUniform_real _) (integrable_finiteUniform_real _) hsum).trans
 have hI (u:ProposalSample (N n) (m+2)→ℝ):Integrable u μ:=integrable_finiteUniform_real _
 rw [integral_const_mul,integral_add (hI (fun s=>‖f s‖^2+‖g s‖^2+‖h s‖^2)) (hI (fun _=>C^2)),integral_add (hI (fun s=>‖f s‖^2+‖g s‖^2)) (hI (fun s=>‖h s‖^2)),integral_add (hI (fun s=>‖f s‖^2)) (hI (fun s=>‖g s‖^2)),integral_const]
 change _≤_
 have hμ:μ.real Set.univ=1:=measureReal_univ_eq_one
 rw [hμ,one_smul]
 change (∫s,‖f s‖^2 ∂μ)≤_ at hf
 change (∫s,‖g s‖^2 ∂μ)≤_ at hG
 have he(s):‖h s‖^2=9*‖near D n ω M l η a i j s‖^2:=by unfold h;rw [norm_mul,mul_pow];norm_num
 have h9:(∫s,‖h s‖^2 ∂μ)≤9*v:=by simp_rw [he];rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hb (by norm_num)
 dsimp only [C];linarith only [hf,hG,h9]
#print axioms estimate
end Vu.DefectActualMesoscopicSlopeVariance
