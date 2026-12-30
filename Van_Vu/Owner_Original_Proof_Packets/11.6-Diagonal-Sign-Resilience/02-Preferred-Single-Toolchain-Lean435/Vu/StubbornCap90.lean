module

public import Vu.StubbornInputs

@[expose] public section

namespace Vu.Stubborn
open Vu.Resilience Finset Filter
open scoped BigOperators Topology
noncomputable section
theorem stubborn_whp_separate_inputs90 (E : (n : ℕ) → ExternalEvents n)
    (hsw_comp : Tendsto (fun n => ((E n).comp.card:ℝ)/prefixSize n) atTop (𝓝 0))
    (xie_rect : Tendsto (fun n => ((E n).rect.card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    (hsw_large : Tendsto (fun n => ((E n).large.card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    {C K : ℝ} (hC : 0 ≤ C) (_hK : 0 ≤ K)
    (xie_span : ∀ᶠ n in atTop, ((E n).spanB.card:ℝ)/prefixSize n ≤ C/((n:ℝ)+1)^99)
    (hsw_atom : ∀ᶠ n in atTop, ((E n).L:ℝ) ≤ K*((n:ℝ)+1)^90) :
    Tendsto failureProbability atTop (𝓝 0) := by
  apply stubborn_whp_of_preprint_estimates E hsw_comp xie_rect hsw_large
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hinf := (tendsto_pow_atTop (α:=ℝ) (n:=9) (by decide)).comp htop
  have hz : Tendsto (fun n : ℕ => C*K/((n:ℝ)+1)^9) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x:=C*K) (f:=atTop)).div_atTop hinf
  apply squeeze_zero' _ _ hz
  · exact .of_forall (fun n => by unfold prefixSize; positivity)
  · filter_upwards [xie_span,hsw_atom] with n hx hy
    let x : ℝ := (n:ℝ)+1
    have hpos : 0 < x := by dsimp [x]; positivity
    change _ ≤ C*K/x^9
    calc
      _ = (((E n).spanB.card:ℝ)/prefixSize n)*(E n).L := by ring
      _ ≤ (C/x^99)*(K*x^90) := mul_le_mul hx hy (by positivity) (by positivity)
      _ = C*K/x^9 := by
        rw [show (99:ℕ)=9+90 by decide,pow_add]
        field_simp [hpos.ne'] <;> ring

theorem stubborn_whp_of_concrete_source_estimates90
    (g : (n : ℕ) → SourceGeometry n)
    (hsw_comp : Tendsto (fun n => ((compFailure (g n)).card:ℝ)/prefixSize n) atTop (𝓝 0))
    (xie_rect : Tendsto (fun n => ((rectFailure n).card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    (hsw_large : Tendsto (fun n => ((atomFailure (g n)).card:ℝ)*colSize n/prefixSize n)
      atTop (𝓝 0))
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (xie_span : ∀ᶠ n in atTop, ((spanFailure n).card:ℝ)/prefixSize n ≤ C/((n:ℝ)+1)^99)
    (hsw_cap : ∀ᶠ n in atTop, ((g n).cap:ℝ) ≤ K*((n:ℝ)+1)^90) :
    Tendsto failureProbability atTop (𝓝 0) :=
  stubborn_whp_separate_inputs90 (fun n => toExternal (g n))
    hsw_comp xie_rect hsw_large hC hK xie_span hsw_cap


#print axioms stubborn_whp_separate_inputs90
#print axioms stubborn_whp_of_concrete_source_estimates90
end
end Vu.Stubborn
