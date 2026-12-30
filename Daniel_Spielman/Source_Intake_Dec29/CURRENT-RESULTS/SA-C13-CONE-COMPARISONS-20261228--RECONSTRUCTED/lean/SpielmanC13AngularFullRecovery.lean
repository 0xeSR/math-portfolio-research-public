import SpielmanC13AngularFrontierRecovery
import Mathlib.Analysis.Real.Pi.Bounds
namespace C13Repair
open MeasureTheory Set SmoothedGaussian BiconicSmoothed
open scoped NNReal ENNReal
noncomputable section
variable {m n:ℕ}
set_option maxHeartbeats 1300000

lemma gaussian_frob_tail (v:ℝ≥0)(r:ℝ)(hr:0<r):
    isotropic v {g:Mat m n|r<‖g‖} ≤ENNReal.ofReal ((m:ℝ)*(n:ℝ)*(v:ℝ)/r^2) := by
  let μ:=isotropic (ι:=Fin n×Fin m) v
  let f:=fun g:Mat m n=>ENNReal.ofReal (‖g‖^2)
  have hr2:0<r^2:=by positivity
  have hs:{g:Mat m n|r<‖g‖}⊆{g|ENNReal.ofReal (r^2)≤f g}:=by
    intro g hg
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg g,show r<‖g‖ from hg])
  have hm:=meas_ge_le_lintegral_div (μ:=μ) (f:=f) (by fun_prop) (ENNReal.ofReal_pos.mpr hr2).ne' ENNReal.ofReal_ne_top
  apply (measure_mono hs).trans (hm.trans _)
  change (∫⁻g:Mat m n,ENNReal.ofReal (‖g‖^2) ∂isotropic v)/ENNReal.ofReal (r^2)≤_
  rw [frobenius_second_moment]
  have he:(Fintype.card (Fin n×Fin m):ℝ≥0∞)*(v:ℝ≥0∞)=ENNReal.ofReal ((m:ℝ)*(n:ℝ)*(v:ℝ)):=by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,ENNReal.ofReal_coe_nnreal,Nat.cast_mul]
    ring
  rw [he,←ENNReal.ofReal_div_of_pos hr2]

/-- Full repaired nonzero angular-normalized conclusion. Unit input witnesses,
positive ambient Gaussian angle, normalized output directions, arbitrary
closed input cones and normalized deterministic centers. -/
theorem angular_frontier_gaussian (K:Set (V m))(hK:IsClosed K)(C:ProperCone ℝ (V n))
    (hm:0<m)(hn:0<n)(hΘ:0<angle C)(ε:ℝ)(he:0<ε)
    (a:Mat m n)(ha:‖a‖≤1)(v:ℝ≥0)(hv:v≠0)(hv1:v≤1):
    isotropic v {g:Mat m n|a+g∈angularFrontierEvent K C ε}≤
      ENNReal.ofReal ((256*(m:ℝ)*((m:ℝ)+1)*((n:ℝ)+1)+(m:ℝ)*(n:ℝ))*Real.sqrt (ε/Real.sqrt v)):=by
  let σ:=Real.sqrt (v:ℝ)
  let q:=Real.sqrt (ε/σ)
  let B:=256*(m:ℝ)*((m:ℝ)+1)*((n:ℝ)+1)
  let d:ℝ:=(m:ℝ)*(n:ℝ)
  have hσ:0<σ:=Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hv))
  have hq:0<q:=Real.sqrt_pos.mpr (div_pos he hσ)
  have hqsq:q^2=ε/σ:=Real.sq_sqrt (by positivity)
  have hε:ε=q^2*σ:=(div_eq_iff hσ.ne').1 hqsq.symm
  have hB:1≤B:=by
    have hm':(1:ℝ)≤m:=by exact_mod_cast hm
    unfold B
    nlinarith [mul_nonneg (show (0:ℝ)≤m by positivity) (show 0≤(m:ℝ)+1 by positivity),Nat.cast_nonneg (α:=ℝ) n,
      mul_nonneg (show 0≤(m:ℝ)*((m:ℝ)+1) by positivity) (show 0≤(n:ℝ) by positivity)]
  have hd:0≤d:=by unfold d;positivity
  change _≤ENNReal.ofReal ((B+d)*q)
  by_cases hq1:1≤q
  · exact (prob_le_one).trans (by rw [←ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal; nlinarith [mul_le_mul hB hq1 (by norm_num : (0:ℝ)≤1) (by linarith),mul_nonneg hd hq.le])
  have hqle:q≤1:=(lt_of_not_ge hq1).le
  let R:ℝ:=2/q
  have hR:2≤R:=by dsimp [R];apply (le_div_iff₀ hq).mpr;linarith
  have hhalf:0<R/2:=by linarith
  let μ:=isotropic (ι:=Fin n×Fin m) v
  let S:Set (Mat m n):={g|a+g∈angularFrontierEvent K C ε}
  let T:Set (Mat m n):={g|a+g∈angularFrontierEvent K C ε∧‖a+g‖≤R}
  let U:Set (Mat m n):={g|R/2<‖g‖}
  have hcover:S⊆T∪U:=by
    intro g hg
    by_cases hc:‖a+g‖≤R
    · exact Or.inl ⟨hg,hc⟩
    · apply Or.inr
      have hnorm:=norm_add_le a g
      change R/2<‖g‖
      linarith
  have hcap:=angular_frontier_capped_gaussian K hK C hn hΘ ε R he (by linarith) a v hv
  have hcap' : μ T≤ENNReal.ofReal (B*q):=by
    apply hcap.trans
    apply ENNReal.ofReal_le_ofReal
    have hv' : 0<(v:ℝ):=by exact_mod_cast (pos_iff_ne_zero.mpr hv)
    have hsqrt : σ≤Real.sqrt (2*Real.pi*v):=Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three,hv'])
    have hden:0<Real.sqrt (2*Real.pi*v):=by positivity
    apply (div_le_iff₀ hden).mpr
    have hcalc:128*(m:ℝ)*((m:ℝ)+1)*((n:ℝ)+1)*R*ε=B*q*σ:=by
      rw [hε]
      unfold R B
      field_simp [hq.ne']
      ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have htail:=gaussian_frob_tail (m:=m) (n:=n) v (R/2) hhalf
  have htail' : μ U≤ENNReal.ofReal (d*q):=by
    apply htail.trans
    apply ENNReal.ofReal_le_ofReal
    have hcalc:d*(v:ℝ)/(R/2)^2=d*(v:ℝ)*q^2:=by
      unfold R
      field_simp [hq.ne']
    change d*(v:ℝ)/(R/2)^2≤d*q
    rw [hcalc]
    have hvle:(v:ℝ)≤1:=by exact_mod_cast hv1
    have h1 : (v:ℝ)*q^2≤q:=by
      nlinarith only [mul_le_mul_of_nonneg_right hvle (sq_nonneg q),mul_nonneg (sub_nonneg.mpr hqle) hq.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 hd
  calc
    _≤μ (T∪U):=measure_mono hcover
    _≤μ T+μ U:=measure_union_le _ _
    _≤ENNReal.ofReal (B*q)+ENNReal.ofReal (d*q):=add_le_add hcap' htail'
    _=_:=by rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring

#print axioms gaussian_frob_tail
#print axioms angular_frontier_gaussian
end
end C13Repair
