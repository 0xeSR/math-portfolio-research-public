import DeficitCover
namespace SyndromeLP
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {I E S G : Type}

theorem finite_fubini (L:List E)(K:List I)(f:E→I→F):
    sumOver L (fun e=>sumOver K (f e))=sumOver K (fun i=>sumOver L (fun e=>f e i)):=by
  induction L with
  | nil=>
    rw [sum_nil]
    have he:(fun i=>sumOver ([]:List E) (fun e=>f e i))=(fun _=>(0:F)):=rfl
    rw [he,sum_zero]
  | cons e L ih=>
    rw [sum_cons,ih]
    have he:(fun i=>sumOver (e::L) (fun a=>f a i))=
        (fun i=>f e i+sumOver L (fun a=>f a i)):=rfl
    rw [he,sum_add]

def weightOf (sites:List I)(supp:E→I→Bool)(w:I→F)(e:E):F :=
  sumOver sites (fun i=>if supp e i then w i else 0)

def useAt (errors:List E)(supp:E→I→Bool)(rate:E→F)(i:I):F :=
  sumOver errors (fun e=>if supp e i then rate e else 0)

theorem incidence_identity (sites:List I)(errors:List E)(supp:E→I→Bool)
    (w:I→F)(rate:E→F):
    sumOver errors (fun e=>rate e*weightOf sites supp w e)=
      sumOver sites (fun i=>w i*useAt errors supp rate i):=by
  have he:
      (fun e=>rate e*weightOf sites supp w e)=
      (fun e=>sumOver sites (fun i=>if supp e i then rate e*w i else 0)):=by
    funext e
    unfold weightOf
    rw [← sum_mul_left]
    apply sum_eq_on;intro i _
    split <;> grind
  rw [he,finite_fubini]
  apply sum_eq_on
  intro i _
  unfold useAt
  rw [← sum_mul_left]
  apply sum_eq_on
  intro e _
  split <;> grind

/-- Exact weak LP dual inequality for an actual finite incidence
packing with physical site capacity on Pauli rate/2. -/
theorem incidence_weak_dual (sites:List I)(errors:List E)(supp:E→I→Bool)
    (a w:I→F)(rate payoff:E→F)
    (hRate:∀ e∈errors,0≤rate e)(hW:∀ i∈sites,0≤w i)
    (hCap:∀ i∈sites,useAt errors supp rate i≤2*a i)
    (hCover:∀ e∈errors,payoff e≤weightOf sites supp w e):
    sumOver errors (fun e=>rate e*payoff e)≤2*sumOver sites (fun i=>a i*w i):=by
  calc
    _ ≤ sumOver errors (fun e=>rate e*weightOf sites supp w e):=by
      apply sum_mono;intro e he
      have h:=Lean.Grind.OrderedRing.mul_nonneg (hRate e he)
        (show 0≤weightOf sites supp w e-payoff e by have h:=hCover e he;grind)
      grind
    _=sumOver sites (fun i=>w i*useAt errors supp rate i):=incidence_identity sites errors supp w rate
    _≤sumOver sites (fun i=>2*(a i*w i)):=by
      apply sum_mono;intro i hi
      have h:=Lean.Grind.OrderedRing.mul_nonneg (hW i hi)
        (show 0≤2*a i-useAt errors supp rate i by have h:=hCap i hi;grind)
      grind
    _=_:=sum_mul_left _ _ _

theorem weight_nonneg (sites:List I)(supp:E→I→Bool)(w:I→F)
    (hW:∀ i∈sites,0≤w i)(e:E):0≤weightOf sites supp w e:=by
  apply sum_nonneg
  intro i hi
  split
  · exact hW i hi
  · grind

theorem weight_scale (sites:List I)(supp:E→I→Bool)(w:I→F)(c:F)(e:E):
    weightOf sites supp (fun i=>c*w i) e=c*weightOf sites supp w e:=by
  unfold weightOf
  rw [←sum_mul_left]
  apply sum_eq_on;intro i _;split <;> grind

def recoveryPayoff (tag:E→Option (S×G))(direct:E→Bool)(d:S→G→F)(e:E):F:=
  match tag e with
  | none=>if direct e then 1 else 0
  | some (s,g)=>1-d s g

/-- A common randomized decoder from a binary logical-support cover,
using doubled site weights and the distinct-color overlap hypothesis.
All nonnegative feasible rates then satisfy the factor-four weak
dual bound; this uses no minimax or strong-LP theorem as an axiom. -/
theorem fixed_decoder_factor_four (sites:List I)(errors:List E)(colors:List G)
    (hcolors:colors.Nodup)(hne:colors≠[])
    (supp:E→I→Bool)(tag:E→Option (S×G))(direct:E→Bool)
    (a w:I→F)(D:S→G→F)
    (hW:∀ i∈sites,0≤w i)
    (hDirect:∀ e∈errors,tag e=none→direct e=true→1≤weightOf sites supp w e)
    (hD:∀ s g,g∈colors→0≤D s g)
    (hpair:∀ s g,g∈colors→∀ h,h∈colors→g≠h→1≤D s g+D s h)
    (hMin:∀ e∈errors,∀ s g,tag e=some (s,g)→g∈colors ∧ D s g≤weightOf sites supp w e):
    ∃ d:S→G→F,(∀ s,Simplex colors (d s)) ∧
      ∀ rate:E→F,(∀ e∈errors,0≤rate e)→
        (∀ i∈sites,useAt errors supp rate i≤2*a i)→
        sumOver errors (fun e=>rate e*recoveryPayoff tag direct d e)≤
           4*sumOver sites (fun i=>a i*w i):=by
  classical
  have hchoose (s:S):∃ d,CoverColor colors (fun g=>2*D s g) d:=
    doubled_cover_feasible colors hcolors hne (D s) (hD s) (hpair s)
  let d:S→G→F:=fun s=>Classical.choose (hchoose s)
  have hd (s:S):CoverColor colors (fun g=>2*D s g) (d s):=Classical.choose_spec (hchoose s)
  refine ⟨d,fun s=>(hd s).1,?_⟩
  intro rate hr hc
  let w2:I→F:=fun i=>2*w i
  have hw2:∀ i∈sites,0≤w2 i:=by
    intro i hi
    exact Lean.Grind.OrderedRing.mul_nonneg (by grind) (hW i hi)
  have hcov:∀ e∈errors,recoveryPayoff tag direct d e≤weightOf sites supp w2 e:=by
    intro e he
    have hw:=weight_nonneg sites supp w hW e
    unfold recoveryPayoff
    rw [weight_scale]
    split
    · rename_i ht
      split
      · rename_i hdir;have h:=hDirect e he ht hdir;grind
      · grind
    · rename_i s g ht
      obtain ⟨hg,hmin⟩:=hMin e he s g ht
      have h:= (hd s).2 g hg
      grind
  have h:=incidence_weak_dual sites errors supp a w2 rate (recoveryPayoff tag direct d) hr hw2 hc hcov
  have he:sumOver sites (fun i=>a i*w2 i)=2*sumOver sites (fun i=>a i*w i):=by
    rw [←sum_mul_left]
    apply sum_eq_on;intro i _;unfold w2;grind
  rw [he] at h
  grind

#print axioms incidence_weak_dual
#print axioms fixed_decoder_factor_four
end SyndromeLP
