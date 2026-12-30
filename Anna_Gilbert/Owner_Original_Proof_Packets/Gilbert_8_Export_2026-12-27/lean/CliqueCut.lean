import BoundedCut
open Finset

/-! Multicolored Clique → length-bounded edge cut, with parameter `K` depending on `k` only.
A self-contained replacement for the cited theorem "BEUC(k) is W[1]-hard". -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
namespace Gilbert.CliqueCut
open Gilbert.Cut

/-- Instance: `k` colours, `m` listed edges for each ordered index `(i,j)`; the `r`-th edge (`1 ≤ r ≤ m`)
joins `a (i,j) r` of colour `i` to `b (i,j) r` of colour `j`. -/
structure Inst where
  U : Type
  k : ℕ
  m : ℕ
  hk : 2 ≤ k
  hm : 1 ≤ m
  col : U → Fin k
  a : Fin k × Fin k → ℕ → U
  b : Fin k × Fin k → ℕ → U
  ha : ∀ g r, col (a g r) = g.1
  hb : ∀ g r, col (b g r) = g.2

variable (I : Inst)

/-- A clique with one vertex of each colour. -/
def Inst.Clique : Prop := ∃ x : Fin I.k → I.U, ∀ i j, i < j → ∃ r, 1 ≤ r ∧ r ≤ I.m ∧
  I.a (i, j) r = x i ∧ I.b (i, j) r = x j

/-- Gadget index: a pair of colours `i < j` and one of `k+1` copies. -/
abbrev Inst.Gad := {g : Fin I.k × Fin I.k // g.1 < g.2} × Fin (I.k + 1)

/-- The parameter: two cuts per gadget and `k` vertex cuts. -/
def Inst.K : ℕ := 2 * Fintype.card I.Gad + I.k
def Inst.A : ℕ := (I.m + 1) ^ 2
def Inst.ell : ℕ := I.m + I.A + 4

/-- Main vertices: terminals, chain vertices `c g 0 … c g (2m+1)`, vertices of the input graph. -/
inductive Pt
  | S | T | c (g : I.Gad) (i : ℕ) | x (u : I.U)

/-- Uncuttable edges. -/
inductive HE
  | start (g : I.Gad) | fin (g : I.Gad)
  | byp (g : I.Gad) (r : Fin I.m)            -- bypass of the `(r+1)`-st edge, length `r + 2`
  | jump (g : I.Gad) (j : Fin (I.m + 1))     -- `c j → c (m+1+j)`
  | enda (g : I.Gad) (r : Fin I.m) | endb (g : I.Gad) (r : Fin I.m)

variable {I}
open Pt HE

def src : HE I → Pt I
  | start _ => S
  | HE.fin g => c g (2 * I.m + 1)
  | byp g r => c g r
  | jump g j => c g j
  | enda g r => c g (I.m + 1 + r)
  | endb g r => c g (I.m + 1 + r)

def dst : HE I → Pt I
  | start g => c g 0
  | HE.fin _ => T
  | byp g r => c g (r + 1)
  | jump g j => c g (I.m + 1 + j)
  | enda g r => x (I.a g.1.1 (r + 1))
  | endb g r => x (I.b g.1.1 (r + 1))

def len : HE I → ℕ
  | start _ => 2
  | HE.fin _ => 2
  | byp _ r => r + 2
  | jump _ _ => I.A
  | enda _ r => I.A - 1 - 2 * r
  | endb _ r => I.A - 1 - 2 * r

/-- Cuttable unit edges: the chains and the edges `x – T`. -/
def soft : Pt I → Pt I → Prop
  | Pt.c g i, Pt.c g' j => g = g' ∧ ((i + 1 = j ∧ i ≤ 2 * I.m) ∨ (j + 1 = i ∧ j ≤ 2 * I.m))
  | Pt.x _, Pt.T => True
  | Pt.T, Pt.x _ => True
  | _, _ => False

/-- Vertices of the unweighted graph: main vertices, and inner vertices `(e, copy, i)`, `1 ≤ i < len e`. -/
abbrev W (I : Inst) := Pt I ⊕ (HE I × Fin (I.K + 1) × ℕ)

def adjU : W I → W I → Prop
  | .inl u, .inl v => soft u v
  | .inl u, .inr (e, _, i) => 1 ≤ i ∧ i < len e ∧ ((u = src e ∧ i = 1) ∨ (u = dst e ∧ i + 1 = len e))
  | .inr (e, _, i), .inl u => 1 ≤ i ∧ i < len e ∧ ((u = src e ∧ i = 1) ∨ (u = dst e ∧ i + 1 = len e))
  | .inr (e, κ, i), .inr (e', κ', j) => e = e' ∧ κ = κ' ∧ 1 ≤ i ∧ 1 ≤ j ∧ i < len e ∧ j < len e ∧
      (i + 1 = j ∨ j + 1 = i)

/-- The unweighted graph: every uncuttable edge is replaced by `K+1` disjoint paths. -/
def Gr (I : Inst) : SimpleGraph (W I) where
  Adj := adjU
  symm := by
    rintro (u | ⟨e, c, i⟩) (v | ⟨e', c', j⟩) h
    · rcases u with _ | _ | ⟨g, i⟩ | u <;> rcases v with _ | _ | ⟨g', j⟩ | v <;>
        simp only [adjU, soft] at *
      exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · obtain ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ := h
      exact ⟨rfl, rfl, h2, h1, h4, h3, h5.symm⟩
  loopless := by
    rintro (u | ⟨e, c, i⟩) h
    · rcases u with _ | _ | ⟨g, i⟩ | u <;> simp only [adjU, soft] at h
      omega
    · simp only [adjU] at h; omega

lemma A_big (I : Inst) : I.A = I.m * I.m + 2 * I.m + 1 := by unfold Inst.A; ring

lemma two_le_len (e : HE I) : 2 ≤ len e := by
  have h1 := A_big I
  have hm := I.hm
  have h0 : I.m ≤ I.m * I.m := Nat.le_mul_of_pos_left _ hm
  rcases e with g | g | ⟨g, r⟩ | ⟨g, j⟩ | ⟨g, r⟩ | ⟨g, r⟩ <;> simp only [len] <;>
    first | omega | (have := r.2; omega)

/-! ### From a clique to a cut: a potential function -/

section potential
variable (x : Fin I.k → I.U) (ρ : I.Gad → ℕ)

open Classical in
/-- Lower bound for the distance from `S` after the cut; `ρ g + 1` is the edge selected in gadget `g`. -/
noncomputable def pot : Pt I → ℤ
  | S => 0
  | T => I.ell + 1
  | Pt.c g i => if i ≤ ρ g then i + 2 else if i ≤ I.m + 1 + ρ g then i + ρ g + 3 else I.A + 2 - I.m + i
  | Pt.x u => if ∃ i, x i = u then I.ell - 1 else I.ell

/-- Extension to the inner vertices. -/
noncomputable def potW : W I → ℤ
  | .inl u => pot x ρ u
  | .inr (e, _, i) => min (pot x ρ (src e) + i) (pot x ρ (dst e) + len e - i)

variable {x ρ}
lemma pot_hard (hρ : ∀ g, ρ g < I.m) (hxa : ∀ g : I.Gad, I.a g.1.1 (ρ g + 1) = x g.1.1.1)
    (hxb : ∀ g : I.Gad, I.b g.1.1 (ρ g + 1) = x g.1.1.2) (e : HE I) :
    pot x ρ (dst e) ≤ pot x ρ (src e) + len e ∧ pot x ρ (src e) ≤ pot x ρ (dst e) + len e := by
  have h1 := A_big I
  have hm := I.hm
  have h0 : I.m ≤ I.m * I.m := Nat.le_mul_of_pos_left _ hm
  have hl : I.ell = I.m + I.A + 4 := rfl
  generalize I.m * I.m = M at *
  rcases e with g | g | ⟨g, r⟩ | ⟨g, j⟩ | ⟨g, r⟩ | ⟨g, r⟩ <;> simp only [len, src, dst, pot] <;> have := hρ g
  · split_ifs <;> omega
  · split_ifs <;> push_cast <;> omega
  · have := r.2; split_ifs <;> push_cast <;> omega
  · have := j.2; split_ifs <;> push_cast <;> omega
  · have := r.2
    have hsel : (r : ℕ) = ρ g → ∃ i, x i = I.a g.1.1 (r + 1) := fun h => ⟨_, by rw [h, hxa g]⟩
    split_ifs with h1 h2 h3 h4 h5 <;> push_cast <;> first | omega | (exfalso; apply_assumption; apply hsel; omega) | skip
    all_goals (rcases eq_or_ne (r : ℕ) (ρ g) with h | h <;> [exact absurd (hsel h) ‹_›; omega])
  · have := r.2
    have hsel : (r : ℕ) = ρ g → ∃ i, x i = I.b g.1.1 (r + 1) := fun h => ⟨_, by rw [h, hxb g]⟩
    split_ifs with h1 h2 h3 h4 h5 <;> push_cast <;> first | omega | skip
    all_goals (rcases eq_or_ne (r : ℕ) (ρ g) with h | h <;> [exact absurd (hsel h) ‹_›; omega])

end potential

/-- The chain edge number `i` of gadget `g`. -/
def ce (g : I.Gad) (i : ℕ) : Sym2 (W I) := s(.inl (Pt.c g i), .inl (Pt.c g (i + 1)))
/-- The edge `x u – T`. -/
def xe (u : I.U) : Sym2 (W I) := s(.inl (Pt.x u), .inl Pt.T)

theorem cut_of_clique (h : I.Clique) :
    ∃ F : Finset (Sym2 (W I)), F.card ≤ I.K ∧ BoundedCut (Gr I) (.inl S) (.inl T) I.ell F := by
  classical
  obtain ⟨x, hx⟩ := h
  have hx' : ∀ g : I.Gad, ∃ ρ, ρ < I.m ∧ I.a g.1.1 (ρ + 1) = x g.1.1.1 ∧ I.b g.1.1 (ρ + 1) = x g.1.1.2 := by
    intro g
    obtain ⟨r, h1, h2, h3, h4⟩ := hx _ _ g.1.2
    exact ⟨r - 1, by omega, by rwa [Nat.sub_add_cancel h1], by rwa [Nat.sub_add_cancel h1]⟩
  choose ρ hρ hxa hxb using hx'
  let F : Finset (Sym2 (W I)) := (univ.image fun g : I.Gad => ce g (ρ g)) ∪
    ((univ.image fun g : I.Gad => ce g (I.m + 1 + ρ g)) ∪ univ.image fun i => xe (x i))
  refine ⟨F, ?_, ?_, ?_⟩
  · have h1 := card_union_le (univ.image fun g : I.Gad => ce g (ρ g))
      ((univ.image fun g : I.Gad => ce g (I.m + 1 + ρ g)) ∪ univ.image fun i => xe (x i))
    have h2 := card_union_le (univ.image fun g : I.Gad => ce g (I.m + 1 + ρ g)) (univ.image fun i => xe (x i))
    have h3 : (univ.image fun g : I.Gad => ce g (ρ g)).card ≤ Fintype.card I.Gad := card_image_le
    have h4 : (univ.image fun g : I.Gad => ce g (I.m + 1 + ρ g)).card ≤ Fintype.card I.Gad := card_image_le
    have h5 : (univ.image fun i => xe (x i)).card ≤ I.k := card_image_le.trans (by simp)
    have h6 : F.card ≤ _ := h1
    unfold Inst.K; omega
  · intro e he
    simp only [F, coe_union, coe_image, coe_univ, Set.image_univ, Set.mem_union, Set.mem_range] at he
    rcases he with ⟨g, rfl⟩ | ⟨g, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨rfl, Or.inl ⟨rfl, by have := hρ g; omega⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, by have := hρ g; omega⟩⟩
    · trivial
  · -- the potential is 1-Lipschitz along surviving edges
    have hard := pot_hard (x := x) hρ hxa hxb
    have step : ∀ u v, ((Gr I).deleteEdges (F : Set (Sym2 (W I)))).Adj u v →
        potW x ρ v ≤ potW x ρ u + 1 := by
      have side : ∀ (e : HE I) (i : ℕ) (u : Pt I), 1 ≤ i → i < len e →
          ((u = src e ∧ i = 1) ∨ (u = dst e ∧ i + 1 = len e)) →
          min (pot x ρ (src e) + i) (pot x ρ (dst e) + len e - i) ≤ pot x ρ u + 1 ∧
          pot x ρ u ≤ min (pot x ρ (src e) + i) (pot x ρ (dst e) + len e - i) + 1 := by
        intro e i u h1 h2 h3
        obtain ⟨h4, h5⟩ := hard e
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
        · constructor
          · exact (min_le_left _ _).trans (by push_cast; omega)
          · rw [← sub_le_iff_le_add]; exact le_min (by push_cast; omega) (by push_cast; omega)
        · have : (len e : ℤ) = i + 1 := by exact_mod_cast h.symm
          constructor
          · exact (min_le_right _ _).trans (by omega)
          · rw [← sub_le_iff_le_add]; exact le_min (by omega) (by omega)
      intro u v huv
      rw [SimpleGraph.deleteEdges_adj] at huv
      obtain ⟨hadj, hnF⟩ := huv
      have hnF : s(u, v) ∉ F := by simpa using hnF
      rcases u with u | ⟨e, c, i⟩ <;> rcases v with v | ⟨e', c', j⟩
      · have hs : soft u v := hadj
        have n1 : ∀ g, s(u, v) ≠ s(Pt.c g (ρ g), Pt.c g (ρ g + 1)) := fun g h => hnF (by
          have : s((Sum.inl u : W I), Sum.inl v) = ce g (ρ g) := congrArg (Sym2.map Sum.inl) h
          rw [this]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ g)))
        have n2 : ∀ g, s(u, v) ≠ s(Pt.c g (I.m + 1 + ρ g), Pt.c g (I.m + 1 + ρ g + 1)) := fun g h => hnF (by
          have : s((Sum.inl u : W I), Sum.inl v) = ce g (I.m + 1 + ρ g) := congrArg (Sym2.map Sum.inl) h
          rw [this]; exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ g))))
        have n3 : ∀ i, s(u, v) ≠ s(Pt.x (x i), Pt.T) := fun i h => hnF (by
          have : s((Sum.inl u : W I), Sum.inl v) = xe (x i) := congrArg (Sym2.map Sum.inl) h
          rw [this]; exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
        show pot x ρ v ≤ pot x ρ u + 1
        rcases u with _ | _ | ⟨g, i⟩ | u <;> rcases v with _ | _ | ⟨g', j⟩ | v <;>
          simp only [soft] at hs
        · -- T – x
          have : ¬ ∃ i, x i = v := fun ⟨i, hi⟩ => n3 i (by rw [hi]; exact Sym2.eq_swap)
          simp only [pot, this, if_false]; omega
        · obtain ⟨rfl, hs⟩ := hs
          have m1 := n1 g; have m2 := n2 g
          have e1 : i ≠ ρ g ∨ j ≠ ρ g + 1 := by
            by_contra hc; push_neg at hc; exact m1 (by rw [hc.1, hc.2])
          have e2 : j ≠ ρ g ∨ i ≠ ρ g + 1 := by
            by_contra hc; push_neg at hc; exact m1 (by rw [hc.1, hc.2]; exact Sym2.eq_swap)
          have e3 : i ≠ I.m + 1 + ρ g ∨ j ≠ I.m + 1 + ρ g + 1 := by
            by_contra hc; push_neg at hc; exact m2 (by rw [hc.1, hc.2])
          have e4 : j ≠ I.m + 1 + ρ g ∨ i ≠ I.m + 1 + ρ g + 1 := by
            by_contra hc; push_neg at hc; exact m2 (by rw [hc.1, hc.2]; exact Sym2.eq_swap)
          have := hρ g
          simp only [pot]; split_ifs <;> omega
        · -- x – T
          have : ¬ ∃ i, x i = u := fun ⟨i, hi⟩ => n3 i (by rw [hi])
          simp only [pot, this, if_false]; omega
      · obtain ⟨h1, h2, h3⟩ := hadj; exact (side e' j u h1 h2 h3).1
      · obtain ⟨h1, h2, h3⟩ := hadj; exact (side e i v h1 h2 h3).2
      · obtain ⟨rfl, rfl, -, -, -, -, h⟩ := hadj
        show min _ _ ≤ min _ _ + 1
        rw [← sub_le_iff_le_add]
        exact le_min ((sub_le_sub_right (min_le_left _ _) _).trans (by omega))
          ((sub_le_sub_right (min_le_right _ _) _).trans (by omega))
    intro p
    have walk : ∀ {u v} (p : ((Gr I).deleteEdges (F : Set (Sym2 (W I)))).Walk u v),
        potW x ρ v ≤ potW x ρ u + p.length := by
      intro u v p
      induction p with
      | nil => simp
      | cons h p ih => have := step _ _ h; simp only [SimpleGraph.Walk.length_cons]; push_cast; omega
    have := walk p
    simp only [potW, pot] at this
    omega

/-! ### From a cut to a clique -/

section reach
variable {F : Finset (Sym2 (W I))}

/-- `u` can be reached from `S` by a surviving walk with at most `n` edges. -/
def R (F : Finset (Sym2 (W I))) (u : W I) (n : ℕ) : Prop :=
  ∃ p : ((Gr I).deleteEdges (F : Set (Sym2 (W I)))).Walk (.inl S) u, p.length ≤ n

lemma R.mono {u : W I} {n n' : ℕ} (h : R F u n) (hn : n ≤ n') : R F u n' :=
  let ⟨p, hp⟩ := h; ⟨p, hp.trans hn⟩

lemma R.step {u v : W I} {n : ℕ} (h : R F u n) (ha : (Gr I).Adj u v) (hF : s(u, v) ∉ F) :
    R F v (n + 1) := by
  obtain ⟨p, hp⟩ := h
  have : ((Gr I).deleteEdges (F : Set (Sym2 (W I)))).Adj u v := by
    rw [SimpleGraph.deleteEdges_adj]; exact ⟨ha, by simpa using hF⟩
  exact ⟨p.concat this, by simp [SimpleGraph.Walk.length_concat, hp]⟩

/-- With at most `K` cut edges, some copy of every uncuttable edge is intact. -/
lemma R.hard {n : ℕ} (e : HE I) (hFG : (F : Set (Sym2 (W I))) ⊆ (Gr I).edgeSet) (hK : F.card ≤ I.K)
    (h : R F (.inl (src e)) n) : R F (.inl (dst e)) (n + len e) := by
  classical
  have hcopy : ∃ c : Fin (I.K + 1), ∀ i v, s((.inr (e, c, i) : W I), v) ∉ F := by
    by_contra hcon
    push_neg at hcon
    choose i v hv using hcon
    have hinj : Function.Injective fun c => s((.inr (e, c, i c) : W I), v c) := by
      intro c c' hcc
      simp only [Sym2.eq_iff] at hcc
      rcases hcc with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1; exact h1.2.1
      · have hadj : (Gr I).Adj (.inr (e, c', i c')) (v c') := hFG (mem_coe.mpr (hv c'))
        rw [← h1] at hadj
        exact hadj.2.1.symm
    have := card_le_card_of_injOn (s := (univ : Finset (Fin (I.K + 1)))) (t := F) _
      (fun c _ => hv c) hinj.injOn
    simp at this; omega
  obtain ⟨c, hc⟩ := hcopy
  have h2 := two_le_len e
  have inner : ∀ i, 1 ≤ i → i < len e → R F (.inr (e, c, i)) (n + i) := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact h.step (v := .inr (e, c, 1)) ⟨le_rfl, hi, Or.inl ⟨rfl, rfl⟩⟩
          (by rw [Sym2.eq_swap]; exact hc _ _)
      · exact (ih hpos (by omega)).step (v := .inr (e, c, i + 1))
          ⟨rfl, rfl, hpos, by omega, by omega, hi, Or.inl rfl⟩ (hc _ _)
  have := (inner (len e - 1) (by omega) (by omega)).step (v := .inl (dst e))
    ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩ (hc _ _)
  exact this.mono (by omega)

/-- Walking along intact chain edges. -/
lemma R.chain {n : ℕ} (g : I.Gad) (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ 2 * I.m + 1)
    (hun : ∀ i, p ≤ i → i < q → ce g i ∉ F) (h : R F (.inl (Pt.c g p)) n) :
    R F (.inl (Pt.c g q)) (n + (q - p)) := by
  induction q, hpq using Nat.le_induction with
  | base => exact h.mono (by omega)
  | succ q hpq ih =>
    have := (ih (by omega) fun i h1 h2 => hun i h1 (by omega)).step (v := .inl (Pt.c g (q + 1)))
      ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩ (hun q hpq (by omega))
    exact this.mono (by omega)

variable (hFG : (F : Set (Sym2 (W I))) ⊆ (Gr I).edgeSet) (hK : F.card ≤ I.K)
  (hT : ¬ R F (.inl Pt.T) I.ell)
include hFG hK hT

lemma start_reach (g : I.Gad) : R F (.inl (Pt.c g 0)) 2 := by
  have h : R F (.inl (src (start g))) 0 := ⟨.nil, by simp⟩
  simpa using R.hard (start g) hFG hK h

/-- Some chain edge is cut in the first half. -/
lemma cut_first (g : I.Gad) : ∃ i, i < I.m ∧ ce g i ∈ F := by
  by_contra hcon
  push_neg at hcon
  refine hT ?_
  have h1 := (start_reach hFG hK hT g).chain g 0 I.m (Nat.zero_le _) (by omega) fun i _ hi => hcon i hi
  have h2 := R.hard (jump g ⟨I.m, by omega⟩) hFG hK h1
  have h3 : R F (.inl (src (HE.fin g))) (2 + (I.m - 0) + I.A) := by
    have e : I.m + 1 + I.m = 2 * I.m + 1 := by ring
    simpa only [dst, src, len, e] using h2
  exact (R.hard (HE.fin g) hFG hK h3).mono (by simp only [len, Inst.ell]; omega)

/-- Some chain edge is cut in the second half. -/
lemma cut_second (g : I.Gad) : ∃ i, I.m ≤ i ∧ i ≤ 2 * I.m ∧ ce g i ∈ F := by
  by_contra hcon
  push_neg at hcon
  refine hT ?_
  have h1 : ∀ q, q ≤ I.m → R F (.inl (Pt.c g q)) (2 + q * (I.m + 1)) := by
    intro q
    induction q with
    | zero => intro _; simpa using start_reach hFG hK hT g
    | succ q ih =>
      intro hq
      refine (R.hard (byp g ⟨q, hq⟩) hFG hK (ih (by omega))).mono ?_
      simp only [len]; rw [Nat.succ_mul]; omega
  have h2 := (h1 I.m le_rfl).chain g I.m (2 * I.m + 1) (by omega) le_rfl fun i h1 h2 => hcon i h1 (by omega)
  refine (R.hard (HE.fin g) hFG hK h2).mono ?_
  have := A_big I
  simp only [len, Inst.ell]; rw [Nat.mul_add]; omega

/-- A gadget with exactly two cut chain edges selects an edge both of whose ends are cut from `T`. -/
lemma select (g : I.Gad) (h2 : ∀ i j l, ce g i ∈ F → ce g j ∈ F → ce g l ∈ F → i = j ∨ i = l ∨ j = l) :
    ∃ r, 1 ≤ r ∧ r ≤ I.m ∧ xe (I.a g.1.1 r) ∈ F ∧ xe (I.b g.1.1 r) ∈ F := by
  obtain ⟨i, him, hi⟩ := cut_first hFG hK hT g
  obtain ⟨j, hjm, hj2, hj⟩ := cut_second hFG hK hT g
  have only : ∀ l, ce g l ∈ F → l = i ∨ l = j := by
    intro l hl; rcases h2 i j l hi hj hl with h | h | h <;> omega
  have hs := (start_reach hFG hK hT g).chain g 0 i (Nat.zero_le _) (by omega)
    fun l _ hl hF => by rcases only l hF with h | h <;> omega
  -- the jump at `i` forces the second cut to lie beyond it
  have hji : I.m + 1 + i ≤ j := by
    by_contra hlt
    refine hT ?_
    have h1 := R.hard (jump g ⟨i, by omega⟩) hFG hK hs
    have h2 := R.chain g (I.m + 1 + i) (2 * I.m + 1) (by omega) le_rfl
      (fun l h1 _ hF => by rcases only l hF with h | h <;> omega) h1
    exact (R.hard (HE.fin g) hFG hK h2).mono (by simp only [len, Inst.ell]; omega)
  have h1 := R.hard (byp g ⟨i, him⟩) hFG hK hs
  have h3 := R.chain g (i + 1) (I.m + 1 + i) (by omega) (by omega)
    (fun l h1 h2 hF => by rcases only l hF with h | h <;> omega) h1
  have hA := A_big I
  have h0 : I.m ≤ I.m * I.m := Nat.le_mul_of_pos_left _ I.hm
  refine ⟨i + 1, by omega, him, ?_, ?_⟩
  · by_contra hn
    have h4 := R.hard (enda g ⟨i, him⟩) hFG hK h3
    have h5 := h4.step (v := .inl Pt.T) trivial hn
    exact hT (h5.mono (by simp only [len, Inst.ell]; omega))
  · by_contra hn
    have h4 := R.hard (endb g ⟨i, him⟩) hFG hK h3
    have h5 := h4.step (v := .inl Pt.T) trivial hn
    exact hT (h5.mono (by simp only [len, Inst.ell]; omega))

end reach

theorem clique_of_cut (F : Finset (Sym2 (W I))) (hK : F.card ≤ I.K)
    (hF : BoundedCut (Gr I) (.inl S) (.inl T) I.ell F) : I.Clique := by
  classical
  obtain ⟨hFG, hcut⟩ := hF
  have hT : ¬ R F (.inl Pt.T) I.ell := fun ⟨p, hp⟩ => absurd (hcut p) (by omega)
  let C : I.Gad → Finset (Sym2 (W I)) := fun g => F.filter fun f => ∃ i, f = ce g i
  let X : Finset (Sym2 (W I)) := F.filter fun f => ∃ u, f = xe u
  have ce_inj : ∀ (g g' : I.Gad) i j, ce g i = ce g' j → g = g' ∧ i = j := by
    intro g g' i j h
    simp only [ce, Sym2.eq_iff, Sum.inl.injEq, Pt.c.injEq] at h
    rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _, h3⟩
    · exact ⟨h1, h2⟩
    · omega
  have xe_inj : ∀ u v : I.U, xe u = xe v → u = v := by
    intro u v h; simpa [xe, Sym2.eq_iff] using h
  have ce_ne : ∀ g i u, (ce g i : Sym2 (W I)) ≠ xe u := by
    intro g i u h; simp [ce, xe] at h
  have hsum : ∑ g, (C g).card + X.card ≤ F.card := by
    have hd : Set.PairwiseDisjoint (↑(univ : Finset I.Gad)) C := by
      intro g _ g' _ hne
      refine disjoint_left.mpr fun f h1 h2 => ?_
      obtain ⟨i, rfl⟩ := (mem_filter.mp h1).2
      obtain ⟨j, hj⟩ := (mem_filter.mp h2).2
      exact hne (ce_inj _ _ _ _ hj).1
    rw [← card_biUnion hd, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (biUnion_subset.mpr fun g _ => filter_subset _ _) (filter_subset _ _))
    · refine disjoint_left.mpr fun f h1 h2 => ?_
      obtain ⟨g, _, h1⟩ := mem_biUnion.mp h1
      obtain ⟨i, rfl⟩ := (mem_filter.mp h1).2
      obtain ⟨u, hu⟩ := (mem_filter.mp h2).2
      exact ce_ne _ _ _ hu
  have hC2 : ∀ g, 2 ≤ (C g).card := by
    intro g
    obtain ⟨i, him, hi⟩ := cut_first hFG hK hT g
    obtain ⟨j, hjm, _, hj⟩ := cut_second hFG hK hT g
    have hne : (ce g i : Sym2 (W I)) ≠ ce g j := fun h => by have := (ce_inj _ _ _ _ h).2; omega
    rw [← card_pair hne]
    refine card_le_card fun f hf => ?_
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_filter.mpr ⟨hi, i, rfl⟩
    · rw [mem_singleton.mp hf]; exact mem_filter.mpr ⟨hj, j, rfl⟩
  have hKdef : I.K = 2 * Fintype.card I.Gad + I.k := rfl
  have hXk : X.card ≤ I.k := by
    have := card_nsmul_le_sum univ (fun g => (C g).card) 2 fun g _ => hC2 g
    simp only [card_univ, smul_eq_mul] at this; omega
  -- every pair of colours has a copy with exactly two cuts
  have good : ∀ p : {g : Fin I.k × Fin I.k // g.1 < g.2}, ∃ r, 1 ≤ r ∧ r ≤ I.m ∧
      xe (I.a p.1 r) ∈ F ∧ xe (I.b p.1 r) ∈ F := by
    intro p
    have : ∃ c : Fin (I.k + 1), (C (p, c)).card ≤ 2 := by
      by_contra hcon
      push_neg at hcon
      have h1 : ∑ g : I.Gad, (2 + if g.1 = p then 1 else 0) ≤ ∑ g, (C g).card := by
        refine sum_le_sum fun g _ => ?_
        split_ifs with h
        · have := hcon g.2; rw [← h] at this; exact this
        · exact hC2 g
      have h2 : ∑ g : I.Gad, (2 + if g.1 = p then 1 else 0) = 2 * Fintype.card I.Gad + (I.k + 1) := by
        rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm, Fintype.sum_prod_type, sum_comm]
        simp
      omega
    obtain ⟨c, hc⟩ := this
    refine select hFG hK hT (p, c) fun i j l hi hj hl => ?_
    by_contra hne
    push_neg at hne
    have hn : ∀ {i j : ℕ}, i ≠ j → (ce (p, c) i : Sym2 (W I)) ≠ ce (p, c) j := fun h h' =>
      h (ce_inj _ _ _ _ h').2
    have h3 : ({ce (p, c) i, ce (p, c) j, ce (p, c) l} : Finset (Sym2 (W I))).card = 3 :=
      card_eq_three.mpr ⟨_, _, _, hn hne.1, hn hne.2.1, hn hne.2.2, rfl⟩
    have h4 : ({ce (p, c) i, ce (p, c) j, ce (p, c) l} : Finset (Sym2 (W I))) ⊆ C (p, c) := by
      intro f hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hi, _, rfl⟩
      · exact mem_filter.mpr ⟨hj, _, rfl⟩
      · exact mem_filter.mpr ⟨hl, _, rfl⟩
    have := card_le_card h4
    omega
  -- every colour is represented
  have rep : ∀ i : Fin I.k, ∃ u, I.col u = i ∧ xe u ∈ F := by
    intro i
    have hk := I.hk
    by_cases h : (i : ℕ) = 0
    · obtain ⟨r, _, _, h1, _⟩ := good ⟨(i, ⟨1, by omega⟩), by rw [Fin.lt_def]; simp [h]⟩
      exact ⟨_, I.ha _ _, h1⟩
    · obtain ⟨r, _, _, _, h1⟩ := good ⟨(⟨0, by omega⟩, i), by rw [Fin.lt_def]; simp; omega⟩
      exact ⟨_, I.hb _ _, h1⟩
  choose y hy hyF using rep
  have himg : univ.image (fun i => (xe (y i) : Sym2 (W I))) = X := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro f hf
      obtain ⟨i, _, rfl⟩ := mem_image.mp hf
      exact mem_filter.mpr ⟨hyF i, _, rfl⟩
    · rw [card_image_of_injective _ fun i j h => by rw [← hy i, ← hy j, xe_inj _ _ h]]
      simpa using hXk
  have uniq : ∀ u, xe u ∈ F → u = y (I.col u) := by
    intro u hu
    have : (xe u : Sym2 (W I)) ∈ univ.image fun i => (xe (y i) : Sym2 (W I)) := by
      rw [himg]; exact mem_filter.mpr ⟨hu, _, rfl⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp this
    have := xe_inj _ _ hi
    rw [← this, hy]
  refine ⟨y, fun i j hij => ?_⟩
  obtain ⟨r, h1, h2, h3, h4⟩ := good ⟨(i, j), hij⟩
  refine ⟨r, h1, h2, ?_, ?_⟩
  · have := uniq _ h3; rwa [I.ha] at this
  · have := uniq _ h4; rwa [I.hb] at this

/-- **Multicolored Clique reduces to length-bounded edge cut**, with parameter `K` a function of `k`:
`K = 2·(k+1)·C(k,2) + k`. -/
theorem clique_iff_cut (I : Inst) : I.Clique ↔
    ∃ F : Finset (Sym2 (W I)), F.card ≤ I.K ∧ BoundedCut (Gr I) (.inl S) (.inl T) I.ell F :=
  ⟨cut_of_clique, fun ⟨F, h, hF⟩ => clique_of_cut F h hF⟩

open Classical in
/-- **Theorem C (Q4), complete chain.** Multicolored Clique with `k` colours reduces to metric repair (and
to increase-only metric repair) with two weights and solution size `K(k)`. -/
theorem clique_iff_metric_repair (I : Inst) :
    (I.Clique ↔ ∃ M, M.card ≤ I.K ∧ MRFeasible (G' (Gr I) (.inl S) (.inl T) I.K) (wt (W I) I.K I.ell) M) ∧
    (I.Clique ↔ ∃ M, M.card ≤ I.K ∧ IOMRFeasible (G' (Gr I) (.inl S) (.inl T) I.K) (wt (W I) I.K I.ell) M) := by
  have h := reduction (Gr I) (.inl S) (.inl T) I.K I.ell
  exact ⟨(clique_iff_cut I).trans h.1.symm, (clique_iff_cut I).trans h.2.symm⟩

end Gilbert.CliqueCut

#print axioms Gilbert.CliqueCut.clique_iff_metric_repair
