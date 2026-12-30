import Replacement
/-! Q2. Link pruning on every layer to a single witnessing history.
Labels may encode cost and pending local choices. -/
namespace Gilbert.PrefixPruning
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement Finset

def Better (p q : State) := ∀ i, p.d i ≤ q.d i ∧ q.r i ≤ p.r i
def score (p : State) := ∑ i, (p.d i - p.r i)
def Best (A : Finset State) (p : State) := p ∈ A ∧ ∀ q ∈ A, Better p q → p = q

lemma equal {p q : State} (a : Better p q) (l : score q ≤ score p) : p = q := by
  have each (i : Fin 3) : p.d i - p.r i ≤ q.d i - q.r i := by
    have := a i; linarith
  have eq (i : Fin 3) : p.d i = q.d i ∧ p.r i = q.r i := by
    have t : q.d i - q.r i ≤ p.d i - p.r i := by
      by_contra! k
      exact l.not_gt (sum_lt_sum (fun j _ => each j) ⟨i,mem_univ _,k⟩)
    have := a i
    constructor <;> linarith
  have d : p.d = q.d := funext fun i => (eq i).1
  have r : p.r = q.r := funext fun i => (eq i).2
  cases p; cases q; simp_all only

lemma best_of_mem {A : Finset State} {p : State} (h : p ∈ A) :
    ∃ q, Best A q ∧ Better p q := by
  classical
  let T := A.filter (Better p)
  have m : p ∈ T := mem_filter.mpr ⟨h,fun _ => ⟨le_rfl,le_rfl⟩⟩
  obtain ⟨q,hq,maxi⟩ := exists_max_image T score ⟨p,m⟩
  obtain ⟨t,g⟩ := mem_filter.mp hq
  refine ⟨q,⟨t,?_⟩,g⟩
  intro r f a
  exact equal a (maxi r (mem_filter.mpr ⟨f,fun i =>
    ⟨(g i).1.trans (a i).1,(a i).2.trans (g i).2⟩⟩))

lemma monotone {p q P Q : State} {K : ℝ} {op : Action}
    (better : Better p q) (a : Equations K p P op) (b : Equations K q Q op)
    (pos : ∀ i, 0 ≤ P.r i) : Better P Q := by
  have h : Rel 0 0 p q := ⟨fun i => (better i).1,fun i _ => (better i).2,
    (better 0).2.trans (le_max_left _ _)⟩
  have s : Safe 0 op := by
    cases op with
    | upper c w => exact a.1.le
    | _ => trivial
  have r := step h s a b pos
  have e : advance 0 0 op = 0 := by
    cases op with
    | keep c w =>
      have l : 0 < w := a.1
      simp [advance,l.le]
    | _ => simp [advance]
  rw [e] at r
  exact fun i => ⟨r.dist i,(all_slots r i).trans (max_le le_rfl (pos i))⟩

variable {L : Type*} (A : ℕ → L → Finset State) (K : ℝ)
  (allowed : ℕ → L → Action → L → Prop)

inductive Pruned : ℕ → L → State → Prop where
  | start {l p} (best : Best (A 0 l) p) : Pruned 0 l p
  | next {n l m p q op} (prior : Pruned n l p) (allow : allowed n l op m)
      (pass : Pass p op) (eq : Equations K p q op) (best : Best (A (n+1) m) q) :
      Pruned (n+1) m q

theorem prefixes
    (nonneg : ∀ n l, ∀ p ∈ A n l, ∀ i, 0 ≤ p.r i)
    (prev : ∀ n m, ∀ q ∈ A (n+1) m, ∃ l p op, p ∈ A n l ∧ allowed n l op m ∧
      Pass p op ∧ Equations K p q op)
    (next : ∀ n l m p op, p ∈ A n l → allowed n l op m → Pass p op →
      ∃ q ∈ A (n+1) m, Equations K p q op)
    (n : ℕ) (m : L) (q : State) (best : Best (A n m) q) : Pruned A K allowed n m q := by
  induction n generalizing m q with
  | zero => exact .start best
  | succ n ih =>
    obtain ⟨l,p,op,h,a,t,e⟩ := prev n m q best.1
    obtain ⟨P,b,d⟩ := best_of_mem h
    have y : Pass P op := by
      cases op with
      | upper c w => exact (d c).2.trans t
      | lower c w => exact le_trans t (d c).1
      | _ => trivial
    obtain ⟨Q,j,r⟩ := next n l m P op b.1 a y
    have u := best.2 Q j (monotone d e r (nonneg _ _ _ best.1))
    subst Q
    exact .next (ih _ _ b) a y r best

end Gilbert.PrefixPruning
#print axioms Gilbert.PrefixPruning.prefixes
