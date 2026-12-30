import scripts.DefectSignedSourceLimits
/-! Compact-source passage for the charged graph Ward equation. The simple
source approximation follows Bourgade--Huang RationalBulk.ExponentialSources;
only the finite charged identity is taken as input, never an unweighted law. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
open scoped BigOperators Topology Classical
namespace Vu.DefectSignedCompactSource
variable {Ω:Type*}[MeasurableSpace Ω]
def FiniteWard (ν:Measure Ω)(s:Ω→AnchoredCountingState)(M:Ω→ℂ)(H:AnchoredCountingState→ℂ)(β:ℝ)(w:ℂ):Prop:=
 ∀ (V:Type) [Fintype V] (v r:V→ℂ), (∀i,(v i).im≠0)→let f:=fun z=>M z*((H (s z)+∑i,r i*((2/(β:ℂ))*anchoredInteraction (s z) w (v i)))*Complex.exp (∑i,r i*anchoredNevanlinna (s z) (v i)))
 Integrable f ν ∧ (∫z,f z ∂ν)=0
theorem compact {T:Type*}[TopologicalSpace T][CompactSpace T][MeasurableSpace T][BorelSpace T][Nonempty T]
 (κ:Measure T)[IsFiniteMeasure κ](γ ρ:T→ℂ)(hγ:Continuous γ)(hρ:Continuous ρ)(hoff:∀t,(γ t).im≠0)
 (ν:Measure Ω)(s:Ω→AnchoredCountingState)(ms:Measurable s)(hLaw:ν.map s=Vu.DefectSignedCMSMarkedSeries.law)(M:Ω→ℂ)(hM:∀ᵐ x ∂ν,‖M x‖≤1)
 (H:AnchoredCountingState→ℂ)(hH:AnchoredGrowth H 2)(β:ℝ){w:ℂ}(hw:w.im≠0)(finite:FiniteWard ν s M H β w):
 let f:=fun z=>M z*((H (s z)+(∫t,ρ t*((2/(β:ℂ))*anchoredInteraction (s z) w (γ t)) ∂κ))*Complex.exp (∫t,ρ t*anchoredNevanlinna (s z) (γ t) ∂κ))
 Integrable f ν ∧ (∫z,f z ∂ν)=0:=by
  classical
  let P := fun t => (γ t, ρ t)
  have hP : Measurable P := (hγ.prodMk hρ).measurable
  let t₀ : T := Classical.choice inferInstance
  let f := fun n => SimpleFunc.approxOn P hP (Set.range P) (P t₀) (Set.mem_range_self t₀) n
  have hmem (n : ℕ) (t : T) : f n t ∈ Set.range P := SimpleFunc.approxOn_mem hP _ n t
  have hlim (t : T) : Tendsto (fun n => f n t) atTop (𝓝 (P t)) :=
    SimpleFunc.tendsto_approxOn hP _ (subset_closure (Set.mem_range_self t))
  have hKr : IsCompact (Set.range γ) := isCompact_range hγ
  have hKoff : ∀ z ∈ Set.range γ, z.im ≠ 0 := by rintro z ⟨t, rfl⟩; exact hoff t
  obtain ⟨CS, hCS, hSb⟩ := exists_compact_resolvent_anchor_bound hKr hKoff
  obtain ⟨CI, hCI, hIb⟩ := exists_compact_interaction_anchor_bound hKr hKoff hw
  obtain ⟨R₀, hR₀⟩ := isCompact_univ.bddAbove_image hρ.norm.continuousOn
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hρb (t : T) : ‖ρ t‖ ≤ R := (hR₀ ⟨t, Set.mem_univ t, rfl⟩).trans (le_max_left _ _)
  let F := fun (s : AnchoredCountingState) (p : ℂ × ℂ) => p.2 * anchoredNevanlinna s p.1
  let G := fun (s : AnchoredCountingState) (p : ℂ × ℂ) => p.2 * ((2 / (β : ℂ)) * anchoredInteraction s w p.1)
  let U := R * CS
  let V := R * ‖2 / (β : ℂ)‖ * CI
  have hU : 0 ≤ U := mul_nonneg hR hCS
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hR (norm_nonneg _)) hCI
  have hFb (s : AnchoredCountingState) (p : ℂ × ℂ) (hp : p ∈ Set.range P) :
      ‖F s p‖ ≤ U * ‖s.val.2‖ := by
    rcases hp with ⟨t, rfl⟩
    dsimp [F, P]
    rw [norm_mul]
    exact (mul_le_mul (hρb t) (hSb s (γ t) (Set.mem_range_self t)) (norm_nonneg _) hR).trans_eq (by ring)
  have hGb (s : AnchoredCountingState) (p : ℂ × ℂ) (hp : p ∈ Set.range P) :
      ‖G s p‖ ≤ V * ‖s.val.2‖ := by
    rcases hp with ⟨t, rfl⟩
    dsimp [G, P]
    simp only [norm_mul]
    exact (mul_le_mul (hρb t) (mul_le_mul_of_nonneg_left (hIb s (γ t) (Set.mem_range_self t))
      (norm_nonneg _)) (by positivity) hR).trans_eq (by ring)
  have hFc (s : AnchoredCountingState) (t : T) : ContinuousAt (F s) (P t) := by
    have hS : ContinuousAt (anchoredNevanlinna s) (P t).1 :=
      (differentiableAt_anchoredNevanlinna s (hoff t)).continuousAt
    exact continuous_snd.continuousAt.mul (hS.comp continuous_fst.continuousAt)
  have hGc (s : AnchoredCountingState) (t : T) : ContinuousAt (G s) (P t) := by
    have hI : ContinuousAt (anchoredInteraction s w) (P t).1 :=
      continuousAt_anchoredInteraction_right s hw (hoff t)
    exact continuous_snd.continuousAt.mul (continuousAt_const.mul
      (hI.comp continuous_fst.continuousAt))
  have hgen (A : AnchoredCountingState → ℂ × ℂ → ℂ) (C : ℝ) (hC : 0 ≤ C)
      (hAb : ∀ s p, p ∈ Set.range P → ‖A s p‖ ≤ C * ‖s.val.2‖)
      (hAc : ∀ s t, ContinuousAt (A s) (P t)) :
      (∀ s, Tendsto (fun n => ∫ t, A s (f n t) ∂κ) atTop (𝓝 (∫ t, A s (P t) ∂κ))) ∧
      (∀ n s, ‖∫ t, A s (f n t) ∂κ‖ ≤ (κ.real Set.univ * C) * (1 + ‖s.val.2‖)) := by
    have hAi (n : ℕ) (s : AnchoredCountingState) : Integrable (fun t => A s (f n t)) κ :=
      ((f n).map (A s)).integrable_of_isFiniteMeasure
    constructor
    · intro s
      exact tendsto_integral_of_dominated_convergence (fun _ : T => C * ‖s.val.2‖)
        (fun n => (hAi n s).aestronglyMeasurable) (integrable_const _)
        (fun n => Filter.Eventually.of_forall (fun t => hAb s (f n t) (hmem n t)))
        (Filter.Eventually.of_forall (fun t => (hAc s t).tendsto.comp (hlim t)))
    · intro n s
      calc
        _ ≤ ∫ t, ‖A s (f n t)‖ ∂κ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : T, C * ‖s.val.2‖ ∂κ :=
          integral_mono (hAi n s).norm (integrable_const _) (fun t => hAb s (f n t) (hmem n t))
        _ = (κ.real Set.univ * C) * ‖s.val.2‖ := by simp only [integral_const, smul_eq_mul]; ring
        _ ≤ (κ.real Set.univ * C) * (1 + ‖s.val.2‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (measureReal_nonneg) hC)
  obtain ⟨hFlim, hFn⟩ := hgen F U hU hFb hFc
  obtain ⟨hGlim, hGn⟩ := hgen G V hV hGb hGc
  have hFm (n : ℕ) : Continuous (fun s => ∫ t, F s (f n t) ∂κ) := by
    change Continuous (fun s => ∫ t, (f n t).2 * anchoredNevanlinna s (f n t).1 ∂κ)
    simp_rw [integral_simple_weighted_source κ (f n)]
    apply continuous_finset_sum
    intro p _
    apply continuous_const.mul
    apply continuous_anchoredNevanlinna
    obtain ⟨t, ht⟩ := SimpleFunc.mem_range.mp p.property
    obtain ⟨u, hu⟩ := hmem n t
    have hp : P u = p.val := hu.trans ht
    rw [← hp]
    exact hoff u
  apply Vu.DefectSignedSourceLimits.limit ν s ms hLaw M hM H hH
    (fun n x => ∫ t, F x (f n t) ∂κ) (fun n x => ∫ t, G x (f n t) ∂κ)
    (fun x => ∫ t, F x (P t) ∂κ) (fun x => ∫ t, G x (P t) ∂κ)
    (κ.real Set.univ * U) (κ.real Set.univ * V)
    (mul_nonneg measureReal_nonneg hU) (mul_nonneg measureReal_nonneg hV)
    hFn hGn hFlim hGlim
  intro n
  let vn:=fun p:(f n).range=>p.val.1
  let rn:=fun p:(f n).range=>((κ.real ((f n) ⁻¹' {p.val}):ℝ):ℂ)*p.val.2
  have hv(p':(f n).range):(vn p').im≠0:=by
    obtain ⟨t,ht⟩:=SimpleFunc.mem_range.mp p'.property
    obtain ⟨q,hq⟩:=hmem n t
    have hq':P q=p'.val:=hq.trans ht
    change p'.val.1.im≠0;rw [←hq'];exact hoff q
  have hJ(x:AnchoredCountingState): (∫t,G x (f n t) ∂κ)=∑i,rn i*((2/(β:ℂ))*anchoredInteraction x w (vn i)):=integral_simple_weighted_source κ (f n) (fun z=>(2/(β:ℂ))*anchoredInteraction x w z)
  have hX(x:AnchoredCountingState): (∫t,F x (f n t) ∂κ)=∑i,rn i*anchoredNevanlinna x (vn i):=integral_simple_weighted_source κ (f n) (anchoredNevanlinna x)
  simpa only [hJ,hX] using finite (f n).range vn rn hv
#print axioms compact
end Vu.DefectSignedCompactSource
