module

public import Vu.StubbornScaleConstants
public import Vu.StubbornBoxRarity
public import Vu.StubbornIntermediateTail
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! Specialize generic normalized-box tails to the actual occupied rounded-net
boxes. Binary tail exponents pay for the bounded integer-center family and
produce an arbitrary real exponential rarity exponent as needed by the
prefix net union. -/
namespace Vu.StubbornOccupiedRarity
open MeasureTheory Filter Finset
open scoped BigOperators ENNReal Topology
open Classical
open Vu.StubbornFiniteNet Vu.StubbornFiniteNetCount Vu.StubbornScaleConstants
open Vu.StubbornIntegerNetCount Vu.StubbornBoxes Vu.StubbornBoxNormalization
open Vu.StubbornBoxRarity Vu.StubbornLowBox Vu.StubbornUniformBoxes
noncomputable section

def densityThreshold (ν δ : ℝ) : ℝ :=
  (lowConstant (ν/4) (δ/4)+4)/(2*Real.pi)

lemma densityThreshold_pos (ν δ : ℝ) : 0<densityThreshold ν δ := by
  unfold densityThreshold lowConstant
  exact div_pos (by linarith [Real.sqrt_nonneg (Real.pi / ((2/Real.pi^2)*(δ/4)*(ν/4)^2))]) (by positivity)

lemma binary_center_absorb {n K : ℕ} (A : Finset ℝ) (M : ℝ)
    (hn : 0<n) (hK : 8≤K) (hM : 2*M≤(K:ℝ)-8)
    (hA : (A.card:ℝ)≤128^n) :
    (1+(A.card:ℝ))*(1/(2:ℝ)^(K*n)) ≤ Real.exp (-M*n) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hAn : 1+(A.card:ℝ)≤(2:ℝ)^(8*n) := by
    have hp : (1:ℝ)≤128^n := one_le_pow₀ (by norm_num)
    have h2 : (2:ℝ)≤2^n := by
      exact (show (2:ℝ)≤2^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hn)
    calc
      _ ≤ 1+128^n := add_le_add_right hA _
      _ ≤ 2*128^n := by linarith
      _ ≤ (2:ℝ)^n*128^n := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [← mul_pow,pow_mul]; norm_num
  have hlog : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hKR : (8:ℝ)≤K := by exact_mod_cast hK
  have hdiff : 0≤(K:ℝ)-8 := by linarith
  have hprod : M≤((K:ℝ)-8)*Real.log 2 := by
    nlinarith only [hM,mul_le_mul_of_nonneg_left hlog hdiff]
  have hp (j : ℕ) : (2:ℝ)^j=Real.exp ((j:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  calc
    _ ≤ (2:ℝ)^(8*n)*(1/(2:ℝ)^(K*n)) := mul_le_mul_of_nonneg_right hAn (by positivity)
    _ = (2:ℝ)^(8*n)/(2:ℝ)^(K*n) := by ring
    _ ≤ Real.exp (-M*n) := by
      rw [hp (8*n), hp (K*n), ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hprod hnR.le]

/-- One occupied box, with binary-exponential bounds for its actual
intermediate and far events, has the precise real-exponential rarity
required by finiteNet_cardinality. -/
theorem occupied_rare_from_binary_tails {n : ℕ} (T ν δ L M : ℝ) (K : ℕ)
    (hn : 1024≤n) (hν : 0<ν) (hν1 : ν≤1) (hδ : 0<δ) (hδ1 : δ≤1)
    (hsize : 2≤δ*(n:ℝ)) (hT : 0<T) (hTlo : cutoff n≤T)
    (hThi : T≤2*ν/Real.sqrt n) (hK : 8≤K) (hM : 2*M≤(K:ℝ)-8)
    (q : Fin n→ℤ)
    (hq : q∈(finiteNet n (Real.sqrt n) T ν L ⌊δ*(n:ℝ)⌋₊).image (boxIndex (netWidth ν T)))
    (hI : Measure.pi (fun i => uniformMeasure (boxLo (netWidth ν T) q i)
      (boxLo (netWidth ν T) q i+netWidth ν T))
      (intermediateEvent (1/T) (Real.pi/(2*moderateUpper δ))) ≤ ENNReal.ofReal (1/(2:ℝ)^(K*n)))
    (hF : ∀ t∈centerSet n T,
      Measure.pi (fun i => uniformMeasure (boxLo (netWidth ν T) q i)
        (boxLo (netWidth ν T) q i+netWidth ν T))
        (farEvent (1/T) t) ≤ ENNReal.ofReal (1/(2:ℝ)^(K*n))) :
    Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/(netWidth ν T:ℝ)))
        (boxLo (netWidth ν T) q i) (boxLo (netWidth ν T) q i+netWidth ν T))
      (boxDensityEvent (netWidth ν T) q (centerSet n T) (Real.sqrt n) (densityThreshold ν δ*T/Real.sqrt n)) ≤
        ENNReal.ofReal (Real.exp (-M*n)) := by
  let h := Real.sqrt (n:ℝ)
  let N := 1/T
  let U := moderateUpper δ
  let ν' := ν/4
  let δ' := δ/4
  let C : ℝ := 34
  let B := densityThreshold ν δ
  let A := centerSet n T
  let m := netWidth ν T
  let l := boxLo m q
  let u := fun i : Fin n => l i+(m:ℝ)
  let ε := 1/(2:ℝ)^(K*n)
  have hnpos : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnpos
  have hh : 0<h := by dsimp [h]; positivity
  have hhn : h^2=(n:ℝ) := Real.sq_sqrt hnR.le
  have hc := scale_width_conditions h T ν hhn hh hn hν hν1 hT hTlo hThi
  have hTsmall : T≤ν/16 := hc.2.1
  have hU : 0<U := by dsimp [U,moderateUpper]; positivity
  have hδ' : 0<δ' := by dsimp [δ']; positivity
  have hν' : 0<ν' := by dsimp [ν']; positivity
  have hCU : C≤δ'*U^2 := by
    dsimp [C,δ',U,moderateUpper]
    rw [Real.sq_sqrt (by positivity : 0≤136/δ)]
    have he : (δ/4)*(136/δ)=34 := by field_simp [hδ.ne'] <;> ring
    rw [he]
  have hU1 : 1≤U := by
    dsimp [U,moderateUpper]
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have hcut : Real.pi/(2*U)<(n:ℝ)^3 := by
    have h1 : Real.pi/(2*U) ≤ Real.pi/2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hnR' : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
    have hpow : (n:ℝ)≤(n:ℝ)^3 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    exact h1.trans_lt ((show Real.pi/2<2 by linarith [Real.pi_lt_four]).trans_le (hnR'.trans hpow))
  have hB : lowConstant ν' δ'+4 ≤ 2*Real.pi*B := by
    dsimp [B,densityThreshold,ν',δ']
    field_simp [Real.pi_ne_zero] <;> ring <;> exact le_rfl
  have hgeo : ∀ z∈intervalBox l u,
      (∑ i, (z i)^2≤C*N^2*n) ∧
      2*δ'*n≤((univ.filter (fun i : Fin n => ν'*N≤|z i|)).card:ℝ) := by
    intro z hz
    have hg := finiteNet_box_geometry h T ν L ⌊δ*(n:ℝ)⌋₊ hν hν1 hT hTsmall hhn q hq z hz
    constructor
    · convert hg.1 using 1 <;> dsimp [C,N] <;> ring
    · have hf := floor_spread_eventual δ hδ hsize
      have hc' : (⌊δ*(n:ℝ)⌋₊:ℝ)≤((univ.filter (fun i : Fin n => ν/(4*T)≤|z i|)).card:ℝ) := by exact_mod_cast hg.2.le
      change 2*(δ/4)*n≤((univ.filter (fun i : Fin n => (ν/4)*(1/T)≤|z i|)).card:ℝ)
      rw [show (ν/4)*(1/T)=ν/(4*T) by ring]
      exact hf.trans hc'
  have hr := box_rarity_of_tails hnpos N U ν' δ' C B ε (by positivity) hU hν' hδ' hCU hcut hB
    (by dsimp [ε]; positivity) l u A hgeo hI hF
  have hA : (A.card:ℝ)≤128^n := center_count_exponential T hnpos hT hTlo
  have hexp := binary_center_absorb A M hnpos hK hM hA
  have hr' := hr.trans (ENNReal.ofReal_le_ofReal hexp)
  have hμ : (fun i : Fin n => uniformMeasure (l i) (u i)) =
      fun i => scaledInterval (ENNReal.ofReal (1/(m:ℝ))) (l i) (u i) := by
    funext i
    unfold uniformMeasure scaledInterval
    dsimp [u]
    rw [add_sub_cancel_left]
  have hevent : intervalBox l u ∩ densityEvent A (Real.sqrt n) (B/(N*Real.sqrt n)) =
      boxDensityEvent m q A h (B*T/h) := by
    have he : B/(N*Real.sqrt n)=B*T/h := by dsimp [N,h]; field_simp [hT.ne',hh.ne'] <;> ring
    rw [he]
    rfl
  rw [hμ,hevent] at hr'
  exact hr'

/-- The only remaining analytic input in this wrapper's statement is an
arbitrary fixed binary rarity for the actual uniform-box far integral. -/
def UniformFarTail (c0 cstar : ℝ) : Prop :=
  ∀ K : ℕ, ∃ n0 : ℕ, ∀ n≥n0, ∀ N : ℝ, 0<N → cstar*Real.sqrt n≤N →
    N/(2:ℝ)^n≤1/(n:ℝ)^90 → ∀ l u : Fin n → ℝ,
      (∀ i, c0*N≤u i-l i) → ∀ t : ℝ,
      Measure.pi (fun i => uniformMeasure (l i) (u i)) (farEvent N t)≤ENNReal.ofReal (1/(2:ℝ)^(K*n))

/-- Eventual per-occupied-box rarity in exactly the form consumed by
finiteNet_cardinality. The threshold B is fixed depending only on ν and δ,
while the exponent M is arbitrary real. -/
theorem eventual_occupied_box_rare (ν δ : ℝ) (hν : 0<ν) (hν1 : ν≤1) (hδ : 0<δ) (hδ1 : δ≤1)
    (hFar : UniformFarTail (ν/16) (1/(2*ν))) (M : ℝ) :
    ∃ n0 : ℕ, ∀ n≥n0, ∀ T : ℝ, 0<T → cutoff n≤T → T≤2*ν/Real.sqrt n →
      ∀ L : ℝ, ∀ q∈(finiteNet n (Real.sqrt n) T ν L ⌊δ*(n:ℝ)⌋₊).image (boxIndex (netWidth ν T)),
        Measure.pi (fun i => scaledInterval (ENNReal.ofReal (1/(netWidth ν T:ℝ)))
          (boxLo (netWidth ν T) q i) (boxLo (netWidth ν T) q i+netWidth ν T))
          (boxDensityEvent (netWidth ν T) q (centerSet n T) (Real.sqrt n) (densityThreshold ν δ*T/Real.sqrt n)) ≤
          ENNReal.ofReal (Real.exp (-M*n)) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (8:ℝ) (2*M+8))
  have hK8 : 8≤K := by exact_mod_cast (le_max_left _ _).trans hK.le
  have hKM : 2*M≤(K:ℝ)-8 := by linarith [(le_max_right (8:ℝ) (2*M+8)).trans hK.le]
  let a0 := Real.pi/(2*moderateUpper δ)
  have ha0 : 0<a0 := by dsimp [a0,moderateUpper]; positivity
  have hc0 : 0<ν/16 := by positivity
  obtain ⟨nI,hnI⟩ := Vu.StubbornIntermediateTail.eventual_intermediate_tail a0 (ν/16) ha0 hc0 K
  obtain ⟨nF,hnF⟩ := hFar K
  obtain ⟨nG,hnG⟩ := Filter.eventually_atTop.mp (eventually_basic_size δ hδ)
  refine ⟨max nG (max nI nF),?_⟩
  intro n hn T hT hTlo hThi L q hq
  have hnG' : nG≤n := by omega
  have hnI' : nI≤n := by omega
  have hnF' : nF≤n := by omega
  obtain ⟨hnlarge,hsize⟩ := hnG n hnG'
  have hnpos : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnpos
  let h := Real.sqrt (n:ℝ)
  have hh : 0<h := by dsimp [h]; positivity
  have hhn : h^2=(n:ℝ) := Real.sq_sqrt hnR.le
  have hcc := scale_width_conditions h T ν hhn hh hnlarge hν hν1 hT hTlo hThi
  have hTsmall := hcc.2.1
  let N := 1/T
  have hN : 0<N := by dsimp [N]; positivity
  have hNlow : (1/(2*ν))*Real.sqrt n≤N := by
    convert hcc.2.2.2.1 using 1
    dsimp [h]
    ring
  have hNhigh : N/(2:ℝ)^n≤1/(n:ℝ)^90 := by
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr
    calc
      N ≤ (2:ℝ)^n/(n:ℝ)^90 := hcc.2.2.2.2
      _ = 1/(n:ℝ)^90*(2:ℝ)^n := by ring
  let l := boxLo (netWidth ν T) q
  let u := fun i : Fin n => l i+(netWidth ν T:ℝ)
  have hwidth : ∀ i, (ν/16)*N≤u i-l i := by
    intro i
    have hlo := (width_bounds ν T hν hT hTsmall).2.1
    dsimp [N,u]
    rw [add_sub_cancel_left]
    convert hlo using 1
    ring
  have hI := hnI n hnI' N hN l u hwidth
  have hF := hnF n hnF' N hN hNlow hNhigh l u hwidth
  exact occupied_rare_from_binary_tails T ν δ L M K hnlarge hν hν1 hδ hδ1 hsize hT hTlo hThi hK8 hKM q hq hI
    (fun t _ => hF t)

#print axioms binary_center_absorb
#print axioms occupied_rare_from_binary_tails
#print axioms eventual_occupied_box_rare
end
end Vu.StubbornOccupiedRarity
