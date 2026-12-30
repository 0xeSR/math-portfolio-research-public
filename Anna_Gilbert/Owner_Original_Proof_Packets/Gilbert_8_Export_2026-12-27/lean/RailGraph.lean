import Disconnected
/-! Q2. A ladder with a single edge per rung, a triangle on each
short edge, and a single long edge joining its two ends. -/
namespace Gilbert.RailGraph
open Finset SimpleGraph
open Gilbert.Glue (PM)
open Gilbert.GraphDecision

inductive V (n : ℕ)
  | s | t
  | pre (i : Fin (n+1)) (b : Bool)
  | mid (i : Fin (n+1)) (b : Bool)
  | post (i : Fin (n+1)) (b : Bool)
  deriving DecidableEq, Fintype

open V
variable {n : ℕ}
abbrev Idx (n : ℕ) := Fin (n+1)

inductive Arc : V n → V n → Prop
  | long : Arc s t
  | entry (b : Bool) : Arc s (pre 0 b)
  | exit (b : Bool) : Arc (post (Fin.last n) b) t
  | first (i : Idx n) : Arc (pre i true) (pre i false)
  | second (i : Idx n) : Arc (post i true) (post i false)
  | short (i : Idx n) (b : Bool) : Arc (pre i b) (post i b)
  | left (i : Idx n) (b : Bool) : Arc (pre i b) (mid i b)
  | right (i : Idx n) (b : Bool) : Arc (mid i b) (post i b)
  | gap (i j : Idx n) (b : Bool) (h : j.val = i.val+1) : Arc (post i b) (pre j b)

lemma ne {u v : V n} (e : Arc u v) : u ≠ v := by cases e <;> simp

def graph (n : ℕ) : SimpleGraph (V n) where
  Adj u v := Arc u v ∨ Arc v u
  symm _ _ := Or.symm
  loopless := fun _ h => ne (h.elim id id) rfl

noncomputable section
open scoped Classical

def W (T : ℕ) (n : ℕ) : ℝ := 2*((T:ℝ)+3)+6*n+2+2*T

def val (T : ℕ) (x : ℕ → ℕ) : V n → V n → ℝ
  | s,t | t,s => W T n
  | pre _ _,pre _ _ => 2*(T:ℝ)+6
  | post _ _,post _ _ => 2*(T:ℝ)
  | pre i _,post j _ | post j _,pre i _ => if i=j then 2 else 4
  | mid i _, _ | _,mid i _ => (x i:ℝ)+1
  | _,_ => (T:ℝ)+3

def wt (T : ℕ) (x : ℕ → ℕ) : Sym2 (V n) → ℝ :=
  Sym2.lift ⟨fun a b => 
    (val T x a b + val T x b a)/2, by
      intro a b; dsimp only; rw [add_comm]⟩

lemma read {T : ℕ} {x : ℕ → ℕ} {a b : V n} (e : Arc a b) :
    wt T x s(a,b) = val T x a b := by
  change ((val T x a b + val T x b a)/2) = _
  cases e <;> simp only [val] <;> ring

lemma pos {T : ℕ} (h : 1 ≤ T) (x : ℕ → ℕ) (a b : V n) (e : Arc a b) :
    0 < val T x a b := by
  have : 0 < (T:ℝ) := by exact_mod_cast h
  cases e <;> simp only [val,W] <;> positivity

def Fits (n T : ℕ) (x : ℕ → ℕ) (io : Bool) :=
  ∃ (d : V n → V n → ℝ) (S : Finset (Sym2 (V n))), PM univ d ∧ S.card ≤ n+1 ∧
    ∀ a b, Arc a b → (s(a,b) ∉ S → d a b = val T x a b) ∧
      (io = true → val T x a b ≤ d a b) ∧ 0 < d a b

theorem bridge (n T : ℕ) (x : ℕ → ℕ) (io : Bool) :
    Repair (graph n) (wt T x) (n+1) io ↔ Fits n T x io := by
  constructor
  · rintro ⟨l,h,ok,inc,sz⟩
    let r := fun e => max 0 (l e)
    have eq : ∀ e ∈ (graph n).edgeSet, r e = l e := fun e m => max_eq_right (h e m).le
    have cr : Gilbert.Cut.Consistent (graph n) r := by
      intro a b g p
      rw [eq _ g,Gilbert.Disconnected.same_walk l r eq p]
      exact ok _ _ g p
    obtain ⟨d,p,k⟩ := Gilbert.MetricBridge.extension _ r (fun _ => le_max_left _ _) cr
    refine ⟨d,_,p,sz,?_⟩
    intro a b e
    have g : (graph n).Adj a b := Or.inl e
    rw [k a b g,eq _ g,← read e]
    refine ⟨fun m => Classical.byContradiction fun ne => m (mem_filter.mpr ⟨mem_edgeFinset.mpr g,ne⟩),
      fun i => inc i _ g,h _ g⟩
  · rintro ⟨d,S,p,sz,fit⟩
    let l : Sym2 (V n) → ℝ := Sym2.lift ⟨d,fun a b => p.symm a (mem_univ _) b (mem_univ _)⟩
    have all : ∀ e ∈ (graph n).edgeSet,
        (e ∉ S → l e = wt T x e) ∧ (io = true → wt T x e ≤ l e) ∧ 0 < l e := by
      intro e
      induction e using Sym2.inductionOn with
      | _ a b =>
        intro g
        change Arc a b ∨ Arc b a at g
        rcases g with g|g
        · rw [read g]; exact fit _ _ g
        · rw [Sym2.eq_swap,read g]; exact fit _ _ g
    refine ⟨l,fun e m => (all e m).2.2,?_,fun i e m => (all e m).2.1 i,le_trans (card_le_card ?_) sz⟩
    · exact Gilbert.MetricBridge.restrict_pm _ l d p (fun _ _ _ => rfl)
    · intro e m
      exact Classical.byContradiction fun a => (mem_filter.mp m).2 ((all _ (mem_edgeFinset.mp (mem_filter.mp m).1)).1 a)

def part (x : ℕ → ℕ) (f : ℕ → Bool) (b : Bool) (j : ℕ) :=
  ∑ i ∈ range j, if f i = b then x i else 0

lemma total (x : ℕ → ℕ) (f : ℕ → Bool) (j : ℕ) :
    part x f true j + part x f false j = ∑ i ∈ range j, x i := by
  unfold part; rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  cases e : f i <;> simp

def Split (n T : ℕ) (x : ℕ → ℕ) :=
  ∃ f : ℕ → Bool, ∀ b, part x f b (n+1) = T

end
end Gilbert.RailGraph
#print axioms Gilbert.RailGraph.bridge
