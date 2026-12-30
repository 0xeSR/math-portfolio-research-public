module

public import Vu.StubbornSourceGeometry
public import Vu.StubbornUnconditionalRarity

@[expose] public section

/-! The unconditional near-atomic prefix concentration estimate. The
coefficient-box rarity theorem is now an actual Lean dependency, rather
than an external hypothesis. -/
namespace Vu.StubbornUnconditionalPrefix
open Finset Filter
open scoped Topology ENNReal BigOperators
open Vu.StubbornSourceGeometry Vu.StubbornPrefixAssembly Vu.StubbornPrefixNet
open Vu.StubbornUnconditionalRarity Vu.StubbornOccupiedRarity
open Vu.StubbornFiniteNetCount Vu.StubbornScaleConstants Vu.Stubborn
noncomputable section

def sourceL (ν δ : ℝ) : ℝ :=
  1 + 4/(δ*ν) + 8*Real.sqrt (2*Real.pi)*Real.exp 18*densityThreshold ν δ

theorem sourceL_properties (ν δ : ℝ) (hν : 0<ν) (hδ : 0<δ) :
    0<sourceL ν δ ∧ 1≤144*sourceL ν δ ∧ 4/(δ*ν)<sourceL ν δ ∧
      8*Real.sqrt (2*Real.pi)*Real.exp 18*densityThreshold ν δ≤sourceL ν δ := by
  let B := densityThreshold ν δ
  have hB : 0<B := densityThreshold_pos ν δ
  have h1 : 0<4/(δ*ν) := by positivity
  have h2 : 0<8*Real.sqrt (2*Real.pi)*Real.exp 18*B := by positivity
  change 0<1+4/(δ*ν)+8*Real.sqrt (2*Real.pi)*Real.exp 18*B ∧
    1≤144*(1+4/(δ*ν)+8*Real.sqrt (2*Real.pi)*Real.exp 18*B) ∧
    4/(δ*ν)<1+4/(δ*ν)+8*Real.sqrt (2*Real.pi)*Real.exp 18*B ∧
    8*Real.sqrt (2*Real.pi)*Real.exp 18*B≤1+4/(δ*ν)+8*Real.sqrt (2*Real.pi)*Real.exp 18*B
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def sourceM (ν δ : ℝ) : ℝ := (512:ℝ)^2+144*sourceL ν δ*netConst ν+4

theorem targetScale_eq_cutoff (n : ℕ) : targetScale n 90=cutoff n := by
  unfold targetScale cutoff
  rw [div_pow,one_pow]
  ring

/-- This is the unconditional finite prefix tail at the chosen scale
N^90/2^N, with the same incompressibility parameters as source geometry. -/
theorem eventual_prefix_bad_normal (ν δ : ℝ) (hν : 0<ν) (hν1 : ν≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) :
    ∀ᶠ n : ℕ in atTop, rowMass (badKernelNormal (n:=n+1) ν (sourceL ν δ)
      (targetScale (n+1) 90) (sparseCap n δ))≤(1/4:ℝ)^(n+1) := by
  obtain ⟨n0,hn0⟩ := eventual_occupied_box_rare_unconditional ν δ hν hν1 hδ hδ1 (sourceM ν δ)
  have hL := sourceL_properties ν δ hν hδ
  have hB := densityThreshold_pos ν δ
  filter_upwards [eventually_ge_atTop (max n0 1024)] with n hn
  have hn1 : n0≤n+1 := by omega
  have hn2 : 1024≤n+1 := by omega
  have hs : δ*((n+1:ℕ):ℝ)≤(sparseCap n δ+1:ℕ) := by
    simpa [Nat.cast_add] using sparseCap_cover n δ
  apply prefix_bad_normal_of_rarity (n+1) hn2 ν δ (sourceL ν δ) (densityThreshold ν δ)
    (sourceM ν δ) (sparseCap n δ) 90 hν hν1 hδ hδ1 hs hL.1 hL.2.1 hL.2.2.1 hB.le hL.2.2.2 le_rfl
  intro T hTlo hThi q hq
  have hT : 0<T := (by unfold targetScale; positivity : 0<targetScale (n+1) 90).trans hTlo
  rw [targetScale_eq_cutoff] at hTlo
  exact hn0 (n+1) hn1 T hT hTlo.le hThi (sourceL ν δ) q
    (by simpa only [sparseCap,Nat.cast_add,Nat.cast_one] using hq)

/-- The original SourceGeometry atomFailure input is now unconditional,
with an actual chosen unit normal and the correct prefix distribution. -/
theorem geometry_atom_unconditional (ν δ : ℝ) (hν : 0<ν) (hν1 : ν≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) :
    Tendsto (fun n => ((atomFailure (geometry n 90 ν δ (sourceL ν δ))).card:ℝ)*colSize n/prefixSize n)
      atTop (𝓝 0) :=
  geometry_atom_tendsto 90 ν δ (sourceL ν δ) (eventual_prefix_bad_normal ν δ hν hν1 hδ hδ1)

#print axioms eventual_prefix_bad_normal
#print axioms geometry_atom_unconditional
end
end Vu.StubbornUnconditionalPrefix
