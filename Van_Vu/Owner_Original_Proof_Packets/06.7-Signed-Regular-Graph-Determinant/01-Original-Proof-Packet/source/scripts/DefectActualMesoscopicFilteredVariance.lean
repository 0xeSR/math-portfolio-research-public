import scripts.DefectActualMesoscopicFilteredExpansion
/-! Quantified variance of the *entire* true two-edge compressed resolvent.
The near, remote, and finite-local polynomial pieces are all included. -/
noncomputable section
open Polynomial Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph
open scoped BigOperators Classical
open GeneralizedBulk.External GeneralizedBulk.External.RegularSpectralData
open Vu.DefectActualMesoscopicLocalPolynomial Vu.DefectActualMesoscopicFilteredExpansion
open Vu.DefectActualMesoscopicOuterFilter Vu.DefectActualMesoscopicAllRadiusGeometry
namespace Vu.DefectActualMesoscopicFilteredVariance
theorem four(a b c d:ℂ):‖a+Complex.I*b+c+d‖^2≤4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2):=by
 have h:‖a+Complex.I*b+c+d‖≤‖a‖+‖b‖+‖c‖+‖d‖:=by
   have h₁:=norm_add_le a (Complex.I*b);rw [norm_mul,Complex.norm_I,one_mul] at h₁
   linarith only [h₁,norm_add_le (a+Complex.I*b) c,norm_add_le (a+Complex.I*b+c) d]
 apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
 nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)]
theorem pair_degree(M:ℕ)(l η:ℝ):(Q₁ M l η).natDegree≤2*M+1 ∧ (Q₂ M l η).natDegree≤2*M+1:=by
 constructor
 · apply natDegree_mul_le.trans;rw [natDegree_X];have h:=Wdegree M l η;omega
 · unfold Q₂;exact (natDegree_C_mul_le _ _).trans ((Wdegree M l η).trans (Nat.le_succ _))
theorem pair_bound(M:ℕ)(l η:ℝ)(hl:1≤l)(hη:|η|≤l)(x:ℝ)(hx:|x|≤l):
 |(Q₁ M l η).eval x|≤(M:ℝ) ∧ |(Q₂ M l η).eval x|≤(M:ℝ):=by
 have hl':0<l:=zero_lt_one.trans_le hl
 have hW:=Wcap M l η x hl' hx
 have h:l*((M:ℝ)/l^2)≤(M:ℝ):=by rw [←mul_div_assoc];apply (div_le_iff₀ (sq_pos_of_pos hl')).mpr;nlinarith only [mul_nonneg (Nat.cast_nonneg M) (mul_nonneg hl'.le (sub_nonneg.mpr hl))]
 simp only [Q₁,Q₂,eval_mul,eval_X,eval_C,abs_mul]
 exact ⟨(mul_le_mul hx hW (abs_nonneg _) hl'.le).trans h,(mul_le_mul hη hW (abs_nonneg _) hl'.le).trans h⟩
variable {d:ℕ}{N:ℕ→ℕ}{Ω:Type*}[MeasurableSpace Ω]
theorem far_cap(D:RegularSpectralData d N Ω)(n:ℕ)(ω:Ω)(hd:0<d)(M:ℕ)(l η a:ℝ)(ha:0<a)(hl:a<l)(hdeg:(d:ℝ)≤l)(i j:Fin 4)(s:ProposalSample (N n) d):
 ‖ctr D n ω (far M l η a) i j s‖≤2*((decay l a)^M/a):=by
 letI:=uniformOrientedProposals_isProbability (N n) d (D.size_pos n) hd
 let f:=fun t:ProposalSample (N n) d=>D.spectralMultiplier n ω (far M l η a) (D.proposalEndpoints n ω t i) (D.proposalEndpoints n ω t j)
 have hb:0≤(decay l a)^M/a:=div_nonneg (pow_nonneg (rate l a ha hl).1 _) ha.le
 have hc(t):‖f t‖≤(decay l a)^M/a:=by
   apply D.spectralCompression_norm_le n ω Finset.univ _ _ hb;intro k _
   unfold far;split_ifs with h
   · simpa only [spectralParameter,Complex.ofReal_zero,zero_add] using exterior M l _ η a ha hl ((D.eigenvalue_abs_le_degree n ω k).trans hdeg) h
   · simpa only [norm_zero] using hb
 have hm:‖∫t,f t ∂uniformOrientedProposals (N n) d‖≤(decay l a)^M/a:=by
   simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ:=uniformOrientedProposals (N n) d) (Filter.Eventually.of_forall hc)
 change ‖f s-_‖≤_;apply (norm_sub_le _ _).trans;linarith only [hc s,hm]
set_option maxHeartbeats 1400000 in
theorem estimate {m:ℕ}(D:RegularSpectralData (m+2) N Ω)(P:Measure Ω)[IsProbabilityMeasure P]
 (hU:∀n,Measure.map (D.spectralRegularGraph n) P=regularGraphLaw (N n) (m+2))
 (n:ℕ)(ω:Ω)(M:ℕ)(l η a:ℝ)(ha:0<a)(hl:a<l)(hdeg:((m+2:ℕ):ℝ)≤l)(hη:0<η)(hηl:η≤l)
 (hg:ω∈geometryGood m D (2*M+1) n)(i j:Fin 4)(v:ℝ)
 (hb:(∫s,‖bulk D n ω M l η a i j s‖^2 ∂uniformOrientedProposals (N n) (m+2))≤v):
 (∫s,‖D.resolvent n ω (spectralParameter 0 η) (D.proposalEndpoints n ω s i) (D.proposalEndpoints n ω s j)-D.proposalMean n ω (spectralParameter 0 η) i j‖^2 ∂uniformOrientedProposals (N n) (m+2))≤
 4*(32*(M:ℝ)^2*(2*(N n:ℝ)^(1/2:ℝ)/(N n:ℝ)+4*(regularBallBound (m+2) (2*M+1):ℝ)/(N n:ℝ))+v+(2*((decay l a)^M/a))^2):=by
 let μ:=uniformOrientedProposals (N n) (m+2)
 letI:=uniformOrientedProposals_isProbability (N n) (m+2) (D.size_pos n) (by omega)
 letI:Nonempty (Fin (N n)×Fin (m+2)):=⟨⟨⟨0,D.size_pos n⟩,⟨0,by omega⟩⟩⟩
 let f:=pc D n ω (Q₁ M l η) i j;let g:=pc D n ω (Q₂ M l η) i j
 let h:=bulk D n ω M l η a i j;let k:=ctr D n ω (far M l η a) i j
 have hl₁:1≤l:=by
   have hx:1≤((m+2:ℕ):ℝ):=by exact_mod_cast (show 1 ≤ m + 2 by omega)
   exact hx.trans hdeg
 have hbd(x:ℝ)(hx:|x|≤((m+2:ℕ):ℝ)):=pair_bound M l η hl₁ ((abs_of_pos hη).symm ▸ hηl) x (hx.trans hdeg)
 have hf:=local_variance D P hU n ω (2*M+1) hg (Q₁ M l η) (pair_degree M l η).1 M (Nat.cast_nonneg _) (fun x hx=>(hbd x hx).1) i j
 have hG:=local_variance D P hU n ω (2*M+1) hg (Q₂ M l η) (pair_degree M l η).2 M (Nat.cast_nonneg _) (fun x hx=>(hbd x hx).2) i j
 let C:=2*((decay l a)^M/a)
 have hk(s):‖k s‖^2≤C^2:=pow_le_pow_left₀ (norm_nonneg _) (far_cap D n ω (by omega) M l η a ha hl hdeg i j s) _
 have hsum(s):‖f s+Complex.I*g s+h s+k s‖^2≤4*(‖f s‖^2+‖g s‖^2+‖h s‖^2+C^2):=(four _ _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add_left (hk s) _) (by norm_num))
 simp_rw [Vu.DefectActualMesoscopicFilteredExpansion.actual D n ω M l η a (ha.trans hl) hη (by omega) i j]
 apply (integral_mono (μ:=μ) (integrable_finiteUniform_real _) (integrable_finiteUniform_real _) hsum).trans
 have hI (u:ProposalSample (N n) (m+2)→ℝ):Integrable u μ:=integrable_finiteUniform_real _
 rw [integral_const_mul,integral_add (hI (fun s=>‖f s‖^2+‖g s‖^2+‖h s‖^2)) (hI (fun _=>C^2)),integral_add (hI (fun s=>‖f s‖^2+‖g s‖^2)) (hI (fun s=>‖h s‖^2)),integral_add (hI (fun s=>‖f s‖^2)) (hI (fun s=>‖g s‖^2)),integral_const]
 change _≤_
 have hμ:μ.real Set.univ=1:=measureReal_univ_eq_one
 rw [hμ,one_smul]
 change (∫s,‖f s‖^2 ∂μ)≤_ at hf
 change (∫s,‖g s‖^2 ∂μ)≤_ at hG
 change (∫s,‖h s‖^2 ∂μ)≤_ at hb
 dsimp only [C];linarith only [hf,hG,hb]
#print axioms four
#print axioms pair_bound
#print axioms far_cap
#print axioms estimate
end Vu.DefectActualMesoscopicFilteredVariance
