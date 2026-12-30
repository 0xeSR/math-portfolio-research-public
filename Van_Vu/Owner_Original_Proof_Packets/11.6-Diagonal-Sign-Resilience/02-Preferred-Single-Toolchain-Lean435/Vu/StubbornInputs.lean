module

public import Vu.Stubborn

@[expose] public section

/-! The event bookkeeping for Vu 11.6 with the precise prefix, section, and normal
predicates. The only external mathematical hypotheses in the final theorem are
quantitative estimates, not abstract event containments or a claimed independence. -/
namespace Vu.Stubborn
open Vu.Resilience Finset Filter
open scoped BigOperators Topology
noncomputable section
open Classical

abbrev Vector (n : ℕ) := Fin (n+1) → ℝ
def realCol {n : ℕ} (v : Col n) : Vector n := fun i => signReal (v i)
def pcols {n : ℕ} (a : Prefix n) : Fin n → Vector n := fun j i => signReal (a i j)
def FullPrefix {n : ℕ} (a : Prefix n) : Prop := LinearIndependent ℝ (pcols a)
def NoExtra {n : ℕ} (a : Prefix n) : Prop :=
  ∀ w : Vector n, (∀ i, w i=1 ∨ w i= -1) →
    w ∈ Submodule.span ℝ (Set.range (pcols a)) →
    ∃ j, w=pcols a j ∨ w= -(pcols a j)
def PrefixTwins {n : ℕ} (a : Prefix n) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ b : Bool, ∀ k, a k i=twist b (a k j)

theorem stable_of_prefix_twins {n : ℕ} (M : SignArray (n+1)) (h : PrefixTwins (pref M)) :
    M ∈ pairStable (n+1) := by
  apply (mem_pairStable M).2; right
  simp only [rowPoss,mem_filter,mem_univ,true_and]
  obtain ⟨i,j,hij,b,hb⟩ := h
  refine ⟨i.castSucc,j.castSucc,?_,b,fun k _ _ => hb k⟩
  exact fun h => hij (Fin.castSucc_injective _ h)

/-- The four graph-independent objects used at dimension N=n+1.
The prefix normal can be any linear functional killing its columns; the analytic
source fixes a unit one. incompressibility is only a prefix-measurable predicate. -/
structure SourceGeometry (n : ℕ) where
  normal : Prefix n → (Vector n →ₗ[ℝ] ℝ)
  kills : ∀ a j, normal a (pcols a j) = 0
  incomp : Prefix n → Prop
  cap : ℕ

def hits {n : ℕ} (g : SourceGeometry n) (a : Prefix n) : Finset (Col n) :=
  univ.filter (fun v => g.normal a (realCol v)=0)

def rectFailure (n : ℕ) : Finset (Prefix n) :=
  univ.filter (fun a => ¬FullPrefix a ∧ ¬PrefixTwins a)

def spanFailure (n : ℕ) : Finset (Prefix n) :=
  univ.filter (fun a => ¬(FullPrefix a ∧ NoExtra a))

def atomFailure {n : ℕ} (g : SourceGeometry n) : Finset (Prefix n) :=
  univ.filter (fun a => g.incomp a ∧ g.cap < (hits g a).card)

def compFailure {n : ℕ} (g : SourceGeometry n) : Finset (SignArray (n+1)) :=
  (nilDet (n+1) \ pairStable (n+1)).filter
    (fun M => FullPrefix (pref M) ∧ ¬g.incomp (pref M))

theorem full_of_not_rect {n : ℕ} (M : SignArray (n+1)) (ht : M ∉ pairStable (n+1))
    (hr : pref M ∉ rectFailure n) : FullPrefix (pref M) := by
  by_contra h
  exact hr (mem_filter.mpr ⟨mem_univ _,h,fun hdup => ht (stable_of_prefix_twins M hdup)⟩)

theorem true_span_cover {n : ℕ} (M : SignArray (n+1))
    (hm : M ∈ nilDet (n+1) \ pairStable (n+1)) : pref M ∈ spanFailure n := by
  rcases mem_sdiff.mp hm with ⟨hd,ht⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro ⟨hi,hclean⟩
  exact ht (clean_span_excludes_residual M hi hclean hd)

theorem last_hit {n : ℕ} (g : SourceGeometry n) (M : SignArray (n+1))
    (hi : FullPrefix (pref M)) (hd : M ∈ nilDet (n+1)) :
    (fun i => M i (Fin.last n)) ∈ hits g (pref M) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hker : Submodule.span ℝ (Set.range (pcols (pref M))) ≤
      LinearMap.ker (g.normal (pref M)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact g.kills _ j
  exact hker (last_mem_span (reals M) (real_det_zero M hd) hi)

/-- The pointwise product bound is derived from the concrete conditional atom event. -/
theorem true_pointwise {n : ℕ} (g : SourceGeometry n) (a : Prefix n)
    (hr : a ∉ rectFailure n) (ha : a ∉ atomFailure g) :
    ((nilDet (n+1) \ pairStable (n+1)).filter (fun M => M ∉ compFailure g ∧ pref M=a)).card ≤
      g.cap := by
  let Z := (nilDet (n+1) \ pairStable (n+1)).filter (fun M => M ∉ compFailure g ∧ pref M=a)
  change Z.card ≤ _
  by_cases inc : g.incomp a
  · have hcap : (hits g a).card ≤ g.cap := by
      by_contra! h
      exact ha (mem_filter.mpr ⟨mem_univ _,inc,h⟩)
    have sub : Z ⊆ (hits g a).image (extend a) := by
      intro M hM
      rcases mem_filter.mp hM with ⟨hMr,_,ha'⟩
      rcases mem_sdiff.mp hMr with ⟨hd,ht⟩
      subst a
      exact mem_image.mpr ⟨_,last_hit g M (full_of_not_rect M ht hr) hd,extend_spec M⟩
    exact (card_le_card sub).trans (card_image_le.trans hcap)
  · have empty : Z=∅ := by
      apply eq_empty_of_forall_notMem
      intro M hM
      rcases mem_filter.mp hM with ⟨hMr,hc,ha'⟩
      subst a
      have hi := full_of_not_rect M (mem_sdiff.mp hMr).2 hr
      exact hc (mem_filter.mpr ⟨hMr,hi,inc⟩)
    simp [empty]

def toExternal {n : ℕ} (g : SourceGeometry n) : ExternalEvents n where
  comp := compFailure g
  rect := rectFailure n
  large := atomFailure g
  spanB := spanFailure n
  L := g.cap
  cover := fun M hm _ _ _ => true_span_cover M hm
  pointwise := fun a _ hr ha => true_pointwise g a hr ha

/-- The concluding theorem with concrete external inputs. Xie 7 controls rank deficit
without repeated columns; Xie 3 controls the actual real cube section. HSW (5.1)
controls an actual compressible singularity remainder; its pre-(5.6) estimate
controls prefixes whose hyperplane contains more than the stated cap of cube points.
The finite event decomposition, determinant and last-column links, multiplication,
all diagonal switches, normalization, and convergence are formal conclusions. -/
theorem stubborn_whp_of_concrete_source_estimates
    (g : (n : ℕ) → SourceGeometry n)
    (hsw_comp : Tendsto (fun n => ((compFailure (g n)).card:ℝ)/prefixSize n) atTop (𝓝 0))
    (xie_rect : Tendsto (fun n => ((rectFailure n).card:ℝ)*colSize n/prefixSize n) atTop (𝓝 0))
    (hsw_large : Tendsto (fun n => ((atomFailure (g n)).card:ℝ)*colSize n/prefixSize n)
      atTop (𝓝 0))
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (xie_span : ∀ᶠ n in atTop, ((spanFailure n).card:ℝ)/prefixSize n ≤ C/((n:ℝ)+1)^99)
    (hsw_cap : ∀ᶠ n in atTop, ((g n).cap:ℝ) ≤ K*((n:ℝ)+1)^2) :
    Tendsto failureProbability atTop (𝓝 0) :=
  stubborn_whp_separate_inputs (fun n => toExternal (g n))
    hsw_comp xie_rect hsw_large hC hK xie_span hsw_cap

#print axioms true_span_cover
#print axioms true_pointwise
#print axioms stubborn_whp_of_concrete_source_estimates
end
end Vu.Stubborn
