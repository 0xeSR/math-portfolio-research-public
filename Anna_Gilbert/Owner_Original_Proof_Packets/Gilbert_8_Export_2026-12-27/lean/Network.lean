import IntervalCount
import CliqueCut

/-! Full expression-tree count for tables satisfying the metric composition
rules, and a finite support bound for the coloured-clique construction. -/
namespace Gilbert.Network
open Finset IntervalCharge

inductive Built (M : ℕ) : ℕ → (ℝ → ℕ) → Finset Row → Prop where
  | leaf {f F} (t : Table f M F) (one : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) :
      Built M 1 f F
  | parallel {s t f g h F G H} (l : Built M s f F) (r : Built M t g G)
      (tab : Table h M H) (rule : ∀ x, h x = min M (f x + g x)) :
      Built M (s+t) h H
  | series {s t f g h F G H} (l : Built M s f F) (r : Built M t g G)
      (tab : Table h M H) (rule : ∀ x y z, Tri x y z → h z ≤ f x + g y)
      (realize : ∀ z, 0 ≤ z → h z < M → ∃ x y, Tri x y z ∧ f x + g y ≤ h z) :
      Built M (s+t) h H

/-- Total components across all M budgets at a node with s leaves. -/
theorem table_bound {M s f F} (b : Built M s f F) : Table f M F ∧ F.card ≤ s*M := by
  induction b with
  | @leaf f F tab one =>
    refine ⟨tab,?_⟩
    rw [one_mul,← card_range M]
    exact card_le_card_of_injOn Prod.fst
      (fun p hp => mem_range.mpr (tab.valid p hp).1)
      (fun p hp q hq e => one p hp q hq e)
  | parallel l r tab rule il ir =>
    refine ⟨tab,?_⟩
    rw [add_mul]
    exact (parallel_count il.1 ir.1 tab rule).trans (Nat.add_le_add il.2 ir.2)
  | series l r tab rule real il ir =>
    refine ⟨tab,?_⟩
    rw [add_mul]
    exact (series_count il.1 ir.1 tab rule real).trans (Nat.add_le_add il.2 ir.2)

open Gilbert.CliqueCut Gilbert.Cut
open Gilbert.CliqueCut.Pt
variable (I : Inst)

theorem parameter_bound :
    I.K ≤ 2 * (I.k * I.k * (I.k + 1)) + I.k := by
  have h : Fintype.card {g : Fin I.k × Fin I.k // g.1 < g.2} ≤ I.k * I.k := by
    simpa using (Fintype.card_subtype_le (fun g : Fin I.k × Fin I.k => g.1 < g.2))
  unfold Inst.K Inst.Gad
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) _

/-- The Lean graph allows natural-number addresses. Only a bounded
portion of each chain or hard path can be incident to an edge. -/
def active : W I → Prop
  | .inl (.c _ n) => n ≤ 2*I.m+1
  | .inl _ => True
  | .inr (e,_,i) => i < len e

theorem active_src (e : HE I) : active I (.inl (src e)) := by
  cases e <;> simp [src,active] <;> omega

theorem active_dst (e : HE I) : active I (.inl (dst e)) := by
  cases e <;> simp [dst,active] <;> omega

theorem active_of_adj {u v : W I} (h : (Gr I).Adj u v) : active I u := by
  change adjU u v at h
  rcases u with u|⟨e,k,i⟩ <;> rcases v with v|⟨e',k',j⟩
  · cases u <;> cases v <;> simp [adjU,soft,active] at *; omega
  · obtain ⟨_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩ := h
    · exact active_src I e'
    · exact active_dst I e'
  · exact h.2.1
  · exact h.2.2.2.2.1

/-- A finite encoding of hard edges. -/
abbrev ECode := I.Gad × Fin 6 × Fin (I.m+1)
def edgeCode : HE I → ECode I
  | .start g => (g,0,0)
  | .fin g => (g,1,0)
  | .byp g r => (g,2,r.castSucc)
  | .jump g r => (g,3,r)
  | .enda g r => (g,4,r.castSucc)
  | .endb g r => (g,5,r.castSucc)

theorem edgeCode_inj : Function.Injective (edgeCode I) := by
  intro a b e
  cases a <;> cases b <;> simp [edgeCode] at e ⊢ <;> exact e

theorem finite_active [Finite I.U] : {v | active I v}.Finite := by
  classical
  letI : Finite (HE I) := Finite.of_injective _ (edgeCode_inj I)
  letI : Fintype (HE I) := Fintype.ofFinite _
  let verts : Set (W I) :=
    {Sum.inl S,Sum.inl T} ∪ Set.range (fun u : I.U => Sum.inl (Pt.x u)) ∪
    Set.range (fun p : I.Gad × Fin (2*I.m+2) => Sum.inl (c p.1 p.2)) ∪
    Set.range (fun p : Σ e : HE I, Fin (I.K+1) × Fin (len e) => Sum.inr (p.1,p.2.1,p.2.2.val))
  have fin : verts.Finite :=
    (((Set.finite_singleton _).insert _).union (Set.finite_range _)).union
      (Set.finite_range _) |>.union (Set.finite_range _)
  refine fin.subset ?_
  rintro (v|⟨e,k,i⟩) h
  · cases v with
    | S => exact Or.inl (Or.inl (Or.inl (by simp)))
    | T => exact Or.inl (Or.inl (Or.inl (by simp)))
    | x u => exact Or.inl (Or.inl (Or.inr ⟨u,rfl⟩))
    | c g n =>
      change n ≤ 2*I.m+1 at h
      exact Or.inl (Or.inr ⟨(g,⟨n,by omega⟩),rfl⟩)
  · exact Or.inr ⟨⟨e,k,⟨i,h⟩⟩,rfl⟩

theorem finite_repair_support [Finite I.U] :
    {u | ∃ v, (G' (Gr I) (.inl S) (.inl T) I.K).Adj u v}.Finite := by
  have h := ((finite_active I).image
      (Sum.inl : W I → Vtx (W I) I.K)).union
      (Set.finite_range (Sum.inr : Fin (I.K+1) × Bool → Vtx (W I) I.K))
  refine h.subset ?_
  rintro (u|y) ⟨v,e⟩
  · refine Or.inl ⟨u,?_,rfl⟩
    cases v with
    | inl v => exact active_of_adj I e
    | inr y =>
      change u = if y.2 then Sum.inl T else Sum.inl S at e
      rw [e]
      split <;> exact True.intro
  · exact Or.inr ⟨y,rfl⟩

end Gilbert.Network
#print axioms Gilbert.Network.table_bound
#print axioms Gilbert.Network.parameter_bound
#print axioms Gilbert.Network.finite_repair_support
