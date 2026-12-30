import IncidenceDual
namespace SyndromeLP
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {I E S G : Type}

/-- The cost of a composed error on a subset of the union of two supports. -/
theorem union_weight_bound (sites:List I) (supp:E→I→Bool)(w:I→F)
    (hW:∀ i∈sites,0≤w i)(e f c:E)
    (hUnion:∀ i∈sites,supp c i=true→supp e i=true∨supp f i=true):
    weightOf sites supp w c≤weightOf sites supp w e+weightOf sites supp w f:=by
  unfold weightOf
  rw [←sum_add]
  apply sum_mono
  intro i hi
  have hw:=hW i hi
  cases hc:supp c i <;> cases he:supp e i <;> cases hf:supp f i <;> grind

/-- Minimum representative of a syndrome color when nonempty; an empty
color has no deficit (chosen cost one). Distinct color composition gives
a direct logical with support contained in the representative union. -/
theorem min_color_cover (sites:List I)(errors:List E)(colors:List G)
    (supp:E→I→Bool)(tag:E→Option (S×G))(direct:E→Bool)(w:I→F)
    (hW:∀ i∈sites,0≤w i)
    (hDirect:∀ e∈errors,tag e=none→direct e=true→1≤weightOf sites supp w e)
    (hTag:∀ e∈errors,∀ s g,tag e=some (s,g)→g∈colors)
    (hComp:∀ e∈errors,∀ f∈errors,∀ s g h,tag e=some (s,g)→tag f=some (s,h)→g≠h→
      ∃ c∈errors,tag c=none∧direct c=true∧
      ∀ i∈sites,supp c i=true→supp e i=true∨supp f i=true):
    ∃ D:S→G→F,
      (∀ s g,g∈colors→0≤D s g)∧
      (∀ s g,g∈colors→∀ h,h∈colors→g≠h→1≤D s g+D s h)∧
      (∀ e∈errors,∀ s g,tag e=some (s,g)→g∈colors∧D s g≤weightOf sites supp w e):=by
  classical
  have hchoose (s:S)(g:G):∃ d:F,
     0≤d ∧ (∀ e∈errors,tag e=some (s,g)→d≤weightOf sites supp w e) ∧
     (d=1∨∃ e∈errors,tag e=some (s,g)∧d=weightOf sites supp w e):=by
    let L:=errors.filter (fun e=>decide (tag e=some (s,g)))
    by_cases hne:L=[]
    · refine ⟨1,by grind,?_,Or.inl rfl⟩
      intro e he ht
      have hm:e∈L:=by simp [L,he,ht]
      simp [hne] at hm
    · obtain ⟨e,he,hmin⟩:=finite_max_exists L hne (fun e=> -weightOf sites supp w e)
      have hm:e∈errors ∧ tag e=some (s,g):=by simpa [L] using he
      refine ⟨weightOf sites supp w e,weight_nonneg sites supp w hW e,?_,Or.inr ⟨e,hm.1,hm.2,rfl⟩⟩
      intro f hf ht
      have hm':f∈L:=by simp [L,hf,ht]
      have h:=hmin f hm'
      grind
  let D:S→G→F:=fun s g=>Classical.choose (hchoose s g)
  have hd (s:S)(g:G):=Classical.choose_spec (hchoose s g)
  refine ⟨D,fun s g _=>(hd s g).1,?_,?_⟩
  · intro s g hg h hh hne
    have h1:0≤D s g:=(hd s g).1
    have h2:0≤D s h:=(hd s h).1
    rcases (hd s g).2.2 with he|⟨e,he,hte,hwe⟩
    · change D s g=1 at he;grind
    rcases (hd s h).2.2 with hf|⟨f,hf,htf,hwf⟩
    · change D s h=1 at hf;grind
    obtain ⟨c,hc,htc,hdc,hu⟩:=hComp e he f hf s g h hte htf hne
    have h3:=hDirect c hc htc hdc
    have h4:=union_weight_bound sites supp w hW e f c hu
    change D s g=weightOf sites supp w e at hwe
    change D s h=weightOf sites supp w f at hwf
    grind
  · intro e he s g ht
    exact ⟨hTag e he s g ht,(hd s g).2.1 e he ht⟩

/-- Actual finite logical-support cover produces a common decoder for all
rate vectors, assuming only the stated composition and direct-cover laws. -/
theorem logical_cover_fixed_decoder (sites:List I)(errors:List E)(colors:List G)
    (hcolors:colors.Nodup)(hne:colors≠[])
    (supp:E→I→Bool)(tag:E→Option (S×G))(direct:E→Bool)(a w:I→F)
    (hW:∀ i∈sites,0≤w i)
    (hDirect:∀ e∈errors,tag e=none→direct e=true→1≤weightOf sites supp w e)
    (hTag:∀ e∈errors,∀ s g,tag e=some (s,g)→g∈colors)
    (hComp:∀ e∈errors,∀ f∈errors,∀ s g h,tag e=some (s,g)→tag f=some (s,h)→g≠h→
      ∃ c∈errors,tag c=none∧direct c=true∧
      ∀ i∈sites,supp c i=true→supp e i=true∨supp f i=true):
    ∃ d:S→G→F,(∀ s,Simplex colors (d s)) ∧
      ∀ rate:E→F,(∀ e∈errors,0≤rate e)→
        (∀ i∈sites,useAt errors supp rate i≤2*a i)→
        sumOver errors (fun e=>rate e*recoveryPayoff tag direct d e)≤
           4*sumOver sites (fun i=>a i*w i):=by
  obtain ⟨D,hD,hpair,hMin⟩:=min_color_cover sites errors colors supp tag direct w hW hDirect hTag hComp
  exact fixed_decoder_factor_four sites errors colors hcolors hne supp tag direct a w D hW hDirect hD hpair hMin

#print axioms min_color_cover
#print axioms logical_cover_fixed_decoder
end SyndromeLP
