import BourgadeHuang.RationalBulk.ChargedRayGrowth
import BourgadeHuang.RationalBulk.GaussianBetaLimit
/-! Strengthens the pinned upstream charged-growth estimates to the expectation
of the *absolute value*, before any phase cancellation. This is what allows
arbitrary signed graph weights of modulus at most one on a joint extension.
Proof calculations adapted from the pinned ChargedGrowth and ChargedRayGrowth
modules; the first Bochner triangle inequality of that proof is removed. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
namespace Vu.DefectSignedCMSAbsolute
set_option maxHeartbeats 1600000
def absolute {d:ℕ}(ν:Measure AnchoredCountingState)(c b z:Fin d→ℂ):ℝ:=
 ∫s,‖chargedObservable c b s z‖ ∂ν
theorem abs_growth {d : ℕ} (hdim : 0<d)
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν] (β : ℝ)
    (hh : ExactHierarchy ν β) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (c : Fin d → ℝ) (b z : Fin d → ℂ)
    (hz : ∀ j, (z j).im ≠ 0) (hd : ChargedDomain (fun j => (c j : ℂ)) b z)
    (hneutral : ∑ j, c j = 0) {B H : ℂ} (hB : 0 < B.im) (hH : 0 < H.im)
    (hb : ∀ j, upperRepresentative (b j) = B) {D K : ℝ} (hD : 0≤D) (_hK : 0≤K)
    (hcoef : ∀ j,|c j|≤K)
    (hcost : ∀ j,‖upperRepresentative (z j)-H‖≤D*min |(z j).im| H.im) :
    absolute ν (fun j => (c j : ℂ)) b z ≤
      ((d:ℝ)*(2*Real.exp (((d:ℝ)*K*D)^2/(4*bulkExponentialScale β)))) *
        Real.exp (-∑ j,c j*|(z j).im|) := by
  let f := fun j s => Real.exp (|c j| *‖upperCenteredPrimitive s (upperRepresentative (z j)) H‖)
  let C := 2*Real.exp (((d:ℝ)*K*D)^2/(4*bulkExponentialScale β))
  have hup j : 0<(upperRepresentative (z j)).im := by simpa using abs_pos.mpr (hz j)
  have hf (j) : Integrable (fun s => (f j s)^d) ν ∧ (∫s,(f j s)^d ∂ν) ≤ C := by
    have h := upperCenteredPrimitive_exp_bound ν β hh ha he (hup j) hH hD
      (show 0≤(d:ℝ)*|c j| by positivity) (by simpa only [upperRepresentative_im] using hcost j)
    have heq s : (f j s)^d = Real.exp (((d:ℝ)*|c j|)*‖upperCenteredPrimitive s (upperRepresentative (z j)) H‖) := by
      simp only [f, ← Real.exp_nat_mul]
      congr 1
      ring
    refine ⟨by simpa only [heq] using h.1, ?_⟩
    simp only [heq]
    apply h.2.trans
    dsimp [C]
    gcongr
    · exact mul_nonneg (by norm_num) (bulkExponentialScale_pos β).le
    · exact hcoef j
  obtain ⟨hpi,hpb⟩ := finite_product_integral_bound hdim ν f
    (fun j => Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_upperCenteredPrimitive (hup j) hH).norm))
    (fun _ _ => (Real.exp_pos _).le) (fun j => (hf j).1) C (fun j => (hf j).2)
  let M := Real.exp (-∑j,c j*|(z j).im|)
  have hpoint s : ‖chargedObservable (fun j => (c j : ℂ)) b s z‖ ≤ M*∏j,f j s :=
    norm_chargedObservable_le_centered_product c b z s hz hd hneutral hB hH hb
  have hi : Integrable (fun s => chargedObservable (fun j => (c j : ℂ)) b s z) ν :=
    (hpi.const_mul M).mono' (measurable_chargedObservable _ _ _ hd).aestronglyMeasurable
      (Eventually.of_forall hpoint)
  calc
    _ ≤ ∫s,M*∏j,f j s ∂ν := integral_mono hi.norm (hpi.const_mul M) hpoint
    _ = M*∫s,∏j,f j s ∂ν := integral_const_mul _ _
    _ ≤ M*((d:ℝ)*C) := mul_le_mul_of_nonneg_left hpb (Real.exp_pos _).le
    _ = _ := by dsimp [M,C]; ring


theorem abs_homogeneous {d : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν] (β : ℝ)
    (hh : ExactHierarchy ν β) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (c : Fin d → ℝ) (b z : Fin d → ℂ)
    (hz : ∀ j, (z j).im ≠ 0) (hd : ChargedDomain (fun j => (c j : ℂ)) b z)
    (hneutral : ∑ j, c j = 0) {B : ℂ} (hB : 0 < B.im)
    (hb : ∀ j, upperRepresentative (b j) = B) :
    ∃ C : ℝ, 0≤C ∧ ∀r : ℝ, 0<r →
      absolute ν (fun j => (c j : ℂ)) b (fun j => (r:ℂ)*z j) ≤
        C * Real.exp (r*(-∑ j,c j*|(z j).im|)) := by
  by_cases hd0 : d=0
  · subst d
    refine ⟨1,zero_le_one,?_⟩
    intro r hr
    simp [absolute,chargedObservable]
  have hdim := Nat.pos_of_ne_zero hd0
  let cost := fun j => ‖upperRepresentative (z j)-Complex.I‖/min |(z j).im| 1
  let D := ∑j,cost j
  let K := ∑j,|c j|
  have hmin j : 0<min |(z j).im| 1 := lt_min (abs_pos.mpr (hz j)) zero_lt_one
  have hcost0 j : 0≤cost j := div_nonneg (norm_nonneg _) (hmin j).le
  have hD : 0≤D := Finset.sum_nonneg (fun j _ => hcost0 j)
  have hK : 0≤K := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hcost j : ‖upperRepresentative (z j)-Complex.I‖≤D*min |(z j).im| 1 := by
    apply (div_le_iff₀ (hmin j)).mp
    exact Finset.single_le_sum (fun j _ => hcost0 j) (Finset.mem_univ j)
  have hcoef j : |c j|≤K := Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  refine ⟨(d:ℝ)*(2*Real.exp (((d:ℝ)*K*D)^2/(4*bulkExponentialScale β))),by positivity,?_⟩
  intro r hr
  have hzr j : (((r:ℂ)*z j):ℂ).im≠0 := by simpa using mul_ne_zero hr.ne' (hz j)
  have hdom : ChargedDomain (fun j => (c j : ℂ)) b (fun j => (r:ℂ)*z j) := by
    refine ⟨hd.1,?_⟩
    intro j hj
    rcases hd.2 j hj with h | h
    · exact Or.inl ⟨by simpa using mul_pos hr h.1,h.2⟩
    · exact Or.inr ⟨by simpa using mul_neg_of_pos_of_neg hr h.1,h.2⟩
  have hratio j : ‖upperRepresentative ((r:ℂ)*z j)-(r:ℂ)*Complex.I‖≤
      D*min |(((r:ℂ)*z j):ℂ).im| (((r:ℂ)*Complex.I):ℂ).im := by
    have h := reflected_ratio_cost_real_mul hr.le
      (show ‖upperRepresentative (z j)-upperRepresentative Complex.I‖≤
        D*min |(z j).im| |Complex.I.im| by simpa [upperRepresentative] using hcost j)
    simpa [upperRepresentative_real_mul _ hr.le, upperRepresentative, abs_of_pos hr, mul_comm Complex.I] using h
  have h := abs_growth hdim ν β hh ha he c b
    (fun j => (r:ℂ)*z j) hzr hdom hneutral hB
    (show 0 < (((r:ℂ)*Complex.I):ℂ).im by simpa) hb hD hK hcoef hratio
  convert h using 1
  congr 2
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    abs_mul,abs_of_pos hr,Finset.mul_sum, Finset.sum_neg_distrib]
  rw [mul_neg, neg_inj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem abs_coefficient {n m : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν] (β : ℝ) (hβ : 0<β)
    (hh : ExactHierarchy ν β) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (eta : Fin m → CMS.Sign) (b : Fin (n+m) → ℂ)
    (hz : ∀j,(coefficientDirection β n eta j).im≠0)
    (hd : ChargedDomain (charges β n m) b (coefficientDirection β n eta))
    (hn : (n:ℝ)=(m:ℝ)*β/2) {B : ℂ} (hB : 0<B.im)
    (hb : ∀j,upperRepresentative (b j)=B) :
    ∃C : ℝ,0≤C ∧ ∀r : ℝ,0<r →
      absolute ν (charges β n m) b
        (fun j => (r:ℂ)*coefficientDirection β n eta j) ≤
        C*Real.exp (r*CMS.binaryObservableRate n m) := by
  have hneutral : ∑j,realCharges β n m j=0 := by rw [sum_realCharges]; linarith
  simpa only [coefficientDirection_abs_im β hβ eta,charges] using
    abs_homogeneous ν β hh ha he (realCharges β n m) b
      (coefficientDirection β n eta) hz hd hneutral hB hb

theorem abs_two_scale {d : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν] (β : ℝ)
    (hh : ExactHierarchy ν β) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (c : Fin d → ℝ) (b : Fin d → ℂ) (xi : Fin d → ℝ) (sigma : Fin d → CMS.Sign)
    (hneutral : ∑j,c j=0) {B : ℂ} (hB : 0<B.im)
    (hb : ∀j,upperRepresentative (b j)=B)
    (hbase : ∀j,(c j:ℂ)≠-1 → 0<(reflectComplex (sigma j) (b j)).im) :
    ∃C : ℝ,∀ᶠr : ℝ in atTop,
      absolute ν (fun j=>(c j:ℂ)) b
        (CMS.twoScaleRay xi (fun _=>0) sigma 0 r)≤C := by
  by_cases hd0 : d=0
  · subst d
    refine ⟨1,Eventually.of_forall (fun r => ?_)⟩
    simp [absolute,chargedObservable]
  have hdim := Nat.pos_of_ne_zero hd0
  let D := ∑j,|xi j|
  let K := ∑j,|c j|
  have hD : 0≤D := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hK : 0≤K := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hcoef j : |c j|≤K := Finset.single_le_sum (f:=fun j=>|c j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have hxi j : |xi j|≤D := Finset.single_le_sum (f:=fun j=>|xi j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  refine ⟨(d:ℝ)*(2*Real.exp (((d:ℝ)*K*D)^2/(4*bulkExponentialScale β))),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have hrp : 0<r := zero_lt_one.trans_le hr
  let z := CMS.twoScaleRay xi (fun _=>0) sigma 0 r
  have hheight j : (reflectComplex (sigma j) (z j)).im=r^2 := by
    simpa only [z,Nat.zero_add,mul_zero,add_zero] using
      reflect_twoScaleRay_im xi (fun _=>0) sigma 0 r j
  have hpos j : 0<(reflectComplex (sigma j) (z j)).im := by rw [hheight]; positivity
  have hz j : (z j).im≠0 := by
    have hp := hpos j
    cases hs : sigma j <;> simp [reflectComplex,hs] at hp
    · exact ne_of_lt (by linarith)
    · exact hp.ne'
  have habs j : |(z j).im|=r^2 := by
    have hp := hpos j
    have ht := hheight j
    cases hs : sigma j <;> simp [reflectComplex,hs] at ht hp
    · rw [abs_of_neg (by linarith)]; exact ht
    · rw [abs_of_pos hp]; exact ht
  have hupper j : upperRepresentative (z j)=(r*xi j:ℝ)+(r^2:ℝ)*Complex.I := by
    apply Complex.ext
    · cases hs : sigma j <;> simp [z,CMS.twoScaleRay,upperRepresentative,CMS.signValue,hs,←Complex.ofReal_pow]
    · simp [upperRepresentative,habs,←Complex.ofReal_pow]
  have hdom : ChargedDomain (fun j=>(c j:ℂ)) b z := by
    refine ⟨?_,?_⟩
    · intro j hj
      have h := congrArg Complex.im (hb j)
      simp only [upperRepresentative_im,hj,abs_zero] at h
      linarith
    · intro j hj
      exact sameOpenHalfPlane_of_reflect_pos (sigma j) (hpos j) (hbase j hj)
  have hcost j : ‖upperRepresentative (z j)-(r^2:ℝ)*Complex.I‖≤D*min |(z j).im| (((r^2:ℝ):ℂ)*Complex.I).im := by
    rw [hupper,habs]
    simp only [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos hrp,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
      Complex.ofReal_im,zero_mul,add_zero,min_self]
    nlinarith [mul_le_mul_of_nonneg_left (hxi j) hrp.le, mul_nonneg hD (show 0≤r^2-r by nlinarith)]
  have h := abs_growth hdim ν β hh ha he c b z hz hdom hneutral hB
    (show 0<(((r^2:ℝ):ℂ)*Complex.I).im by simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,zero_mul,mul_one,add_zero] using sq_pos_of_pos hrp) hb hD hK hcoef hcost
  simp only [habs,←Finset.sum_mul,hneutral,zero_mul,neg_zero,Real.exp_zero,mul_one] at h
  exact h

#print axioms abs_coefficient
#print axioms abs_two_scale
end Vu.DefectSignedCMSAbsolute
