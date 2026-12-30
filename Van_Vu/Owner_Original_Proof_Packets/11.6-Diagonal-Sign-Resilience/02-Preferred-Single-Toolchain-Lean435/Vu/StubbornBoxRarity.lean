module

public import Vu.StubbornLowBox
public import Vu.StubbornDensityFourier
public import Vu.StubbornMomentMarkov
public import Vu.StubbornIntegerNetCount
public import Vu.StubbornUniformBoxes

@[expose] public section

namespace Vu.StubbornBoxRarity
open MeasureTheory Finset
open scoped BigOperators ENNReal
open Vu.StubbornLowBox Vu.StubbornDensityFourier Vu.StubbornMomentMarkov
open Vu.StubbornBoxNormalization Vu.StubbornIntegerNetCount Vu.StubbornUniformBoxes Vu.StubbornJitterCells
noncomputable section

def intermediateEvent {n : ℕ} (N a : ℝ) : Set (Fin n → ℝ) :=
  {z | 1/(N*Real.sqrt n) ≤ ∫ θ in a/N..(n:ℝ)^3/N, ∏ i, |Real.cos (z i*θ)|}

def farEvent {n : ℕ} (N t : ℝ) : Set (Fin n → ℝ) :=
  {z | 2/(N*Real.sqrt n) ≤
      ‖∫ θ : ℝ, Vu.StubbornFarMoment.phaseWeight (-t) ((n:ℝ)/2) ((n:ℝ)^3/N) θ *
          ∏ i, (Real.cos (z i*θ):ℂ)‖}

/-- Combine low-frequency deterministic suppression with the two actual
uniform-box tail bounds. No independence or union penalty between
frequencies is assumed. -/
theorem box_rarity_of_tails {n : ℕ} (hn : 0<n) (N U ν δ C B ε : ℝ)
    (hN : 0<N) (hU : 0<U) (hν : 0<ν) (hδ : 0<δ) (hC : C≤δ*U^2)
    (hcut : Real.pi/(2*U)<(n:ℝ)^3) (hB : lowConstant ν δ+4 ≤ 2*Real.pi*B)
    (hε : 0≤ε) (l u : Fin n → ℝ) (A : Finset ℝ)
    (hgeometry : ∀ z∈intervalBox l u,
      (∑ i, (z i)^2≤C*N^2*n) ∧
      2*δ*n≤((univ.filter (fun i : Fin n => ν*N≤|z i|)).card:ℝ))
    (hI : Measure.pi (fun i => uniformMeasure (l i) (u i))
      (intermediateEvent (n:=n) N (Real.pi/(2*U))) ≤ ENNReal.ofReal ε)
    (hF : ∀ t∈A, Measure.pi (fun i => uniformMeasure (l i) (u i))
      (farEvent (n:=n) N t) ≤ ENNReal.ofReal ε) :
    Measure.pi (fun i => uniformMeasure (l i) (u i))
      (intervalBox l u ∩ densityEvent A (Real.sqrt n) (B/(N*Real.sqrt n))) ≤
      ENNReal.ofReal ((1+(A.card:ℝ))*ε) := by
  let μ := Measure.pi (fun i => uniformMeasure (l i) (u i))
  let a0 := Real.pi/(2*U)
  let s := Real.sqrt (n:ℝ)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<s := by dsimp [s]; positivity
  have ha : 0<a0/N := by dsimp [a0]; positivity
  have hab : a0/N<(n:ℝ)^3/N := div_lt_div_of_pos_right hcut hN
  have hns : 0<N*s := mul_pos hN hs
  have hs2 : s^2=(n:ℝ) := Real.sq_sqrt hnR.le
  have hsub : intervalBox l u ∩ densityEvent A s (B/(N*s)) ⊆
      intermediateEvent N a0 ∪ ⋃ t∈A, farEvent N t := by
    intro z hz
    obtain ⟨t,ht,hd⟩ := hz.2
    have hg := hgeometry z hz.1
    have hlo := low_box_bound hn z N U ν δ C hN hU hν hδ hC hg.1 hg.2
    have hden := density_three_ranges s hs z t (a0/N) ((n:ℝ)^3/N) ha hab
    rw [hs2] at hden
    by_contra hbad
    have hmid : ¬z∈intermediateEvent N a0 := fun hm => hbad (Or.inl hm)
    have hfar : ¬z∈farEvent N t := fun hf => hbad (Or.inr (Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ht,hf⟩⟩))
    have hm : (∫ θ in a0/N..(n:ℝ)^3/N, ∏ i, |Real.cos (z i*θ)|) < 1/(N*s) := lt_of_not_ge hmid
    have hf : ‖∫ θ : ℝ, Vu.StubbornFarMoment.phaseWeight (-t) ((n:ℝ)/2) ((n:ℝ)^3/N) θ *
          ∏ i, (Real.cos (z i*θ):ℂ)‖ < 2/(N*s) := lt_of_not_ge hfar
    have h1 : 2*Real.pi*(B/(N*s)) ≤ 2*Real.pi*smoothedDensity s z t :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    have h2 : lowConstant ν δ/(N*s)+4/(N*s) ≤ 2*Real.pi*(B/(N*s)) := by
      calc
        _ = (lowConstant ν δ+4)/(N*s) := by ring
        _ ≤ (2*Real.pi*B)/(N*s) := div_le_div_of_nonneg_right hB hns.le
        _ = _ := by ring
    have hl : (∫ θ in Set.Icc (-(a0/N)) (a0/N), ∏ i, |Real.cos (z i*θ)|) ≤ lowConstant ν δ/(N*s) := by
      simpa only [a0,s,neg_div] using hlo
    have hstrict := add_lt_add (add_lt_add_of_le_of_lt hl (mul_lt_mul_of_pos_left hm (by norm_num : (0:ℝ)<2))) hf
    have he : lowConstant ν δ/(N*s)+2*(1/(N*s))+2/(N*s) = lowConstant ν δ/(N*s)+4/(N*s) := by ring
    rw [he] at hstrict
    exact (not_lt_of_ge (h2.trans (h1.trans hden))) hstrict
  have hUF := finite_event_union μ A (farEvent N) ε hε hF
  have htot := event_split μ _ _ _ ε ((A.card:ℝ)*ε) hε (by positivity) hsub hI hUF
  convert htot using 1
  ring

#print axioms box_rarity_of_tails
end
end Vu.StubbornBoxRarity
