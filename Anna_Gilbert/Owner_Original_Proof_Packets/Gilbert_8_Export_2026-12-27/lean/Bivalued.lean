import Mathlib
open Finset

/-! Q1: bi-valued metric repair on planar graphs. Machine-checked parts:
* `reduction_value`, `reduction_value_strip`: the optimum of the assembled instance is
  `Σ c₀ + |E(H)| + VC(H)` (resp. `Σ c₀ + 2|E(H)| + VC(H)`), for every graph `H`;
* the gadget tables (exhaustive cycle enumeration, evaluated by the kernel).
Not formalized: planarity, Lemma A2 (which cycles of the assembled graph are broken), and the cited
NP-completeness of planar vertex cover. -/

namespace Gilbert.Bivalued
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- `C` is a vertex cover. -/
def IsVC (C : Finset V) : Prop := ∀ u v, H.Adj u v → u ∈ C ∨ v ∈ C

/-- Ports of `H`: the darts. `p_{u→v}` is the dart from `u` to `v`. -/
abbrev Ports := Finset H.Dart

/-- Vertices with at least one unpaid port. -/
def unpaid (P : Ports H) : Finset V := univ.filter fun u => ∃ d : H.Dart, d.fst = u ∧ d ∉ P

/-- Edges none of whose two ports is chosen. -/
def bare (P : Ports H) : Finset (Sym2 V) := H.edgeFinset.filter fun e => ∀ d ∈ P, d.edge ≠ e

/-- Cost of a port set: the ports, the vertex gadgets `c₀ u + [some port of u is unpaid]`. -/
def cost (c₀ : V → ℕ) (P : Ports H) : ℕ := P.card + ∑ u, c₀ u + (unpaid H P).card

/-- Lower bound: every port set yields a vertex cover of size at most `cost − Σc₀ − |E|`, where each
bare edge is charged one extra unit. -/
theorem cover_of_ports (P : Ports H) :
    ∃ C, IsVC H C ∧ C.card + H.edgeFinset.card ≤ P.card + (unpaid H P).card + (bare H P).card := by
  classical
  -- edges both of whose ports are chosen
  let two : Finset (Sym2 V) := H.edgeFinset.filter fun e => ∀ d : H.Dart, d.edge = e → d ∈ P
  let pick : Sym2 V → V := fun e => (Quot.out e).1
  have hpick : ∀ u v, pick s(u, v) = u ∨ pick s(u, v) = v := by
    intro u v
    have : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq _
    rw [Sym2.eq_iff] at this
    rcases this with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [pick, h]
  refine ⟨unpaid H P ∪ two.image pick, ?_, ?_⟩
  · intro u v huv
    by_cases hm : s(u, v) ∈ two
    · have : pick s(u, v) ∈ two.image pick := mem_image_of_mem _ hm
      rcases hpick u v with h | h <;> rw [h] at this
      · exact Or.inl (mem_union_right _ this)
      · exact Or.inr (mem_union_right _ this)
    · have : ∃ d : H.Dart, d.edge = s(u, v) ∧ d ∉ P := by
        by_contra hcon; push_neg at hcon
        exact hm (mem_filter.mpr ⟨by simpa using huv, hcon⟩)
      obtain ⟨d, hd, hdP⟩ := this
      have hmem : d.fst ∈ unpaid H P := mem_filter.mpr ⟨mem_univ _, d, rfl, hdP⟩
      have : d.fst = u ∨ d.fst = v := by
        have h1 : s(d.fst, d.snd) = s(u, v) := hd
        rw [Sym2.eq_iff] at h1; tauto
      rcases this with h | h <;> rw [h] at hmem
      · exact Or.inl (mem_union_left _ hmem)
      · exact Or.inr (mem_union_left _ hmem)
  · -- count ports edge by edge
    have hcount : H.edgeFinset.card + two.card ≤ P.card + (bare H P).card := by
      have h1 : P.card = ∑ e ∈ H.edgeFinset, (P.filter fun d => d.edge = e).card :=
        card_eq_sum_card_fiberwise fun d _ => by simp
      have h2 : two.card = ∑ e ∈ H.edgeFinset, if (∀ d : H.Dart, d.edge = e → d ∈ P) then 1 else 0 := by
        simp only [two, card_filter]
      have h3 : (bare H P).card = ∑ e ∈ H.edgeFinset, if (∀ d ∈ P, d.edge ≠ e) then 1 else 0 := by
        simp only [bare, card_filter]
      rw [h1, h2, h3, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      induction e with | _ u v =>
      have huv : H.Adj u v := by simpa using he
      let d1 : H.Dart := ⟨(u, v), huv⟩
      have e1 : d1.edge = s(u, v) := rfl
      have e2 : d1.symm.edge = s(u, v) := by simp [e1]
      by_cases ha : ∀ d : H.Dart, d.edge = s(u, v) → d ∈ P
      · have : ({d1, d1.symm} : Finset H.Dart) ⊆ P.filter fun d => d.edge = s(u, v) := by
          intro d hd
          simp only [mem_insert, mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact mem_filter.mpr ⟨ha _ e1, e1⟩
          · exact mem_filter.mpr ⟨ha _ e2, e2⟩
        have h2 := card_le_card this
        rw [card_pair (d1.symm_ne).symm] at h2
        rw [if_pos ha]; omega
      · rw [if_neg ha]
        by_cases hb : ∀ d ∈ P, d.edge ≠ s(u, v)
        · rw [if_pos hb]; omega
        · push_neg at hb
          obtain ⟨d, hd, hde⟩ := hb
          have : 0 < (P.filter fun d => d.edge = s(u, v)).card :=
            card_pos.mpr ⟨d, mem_filter.mpr ⟨hd, hde⟩⟩
          omega
    have h1 := card_union_le (unpaid H P) (two.image pick)
    have h2 : (two.image pick).card ≤ two.card := card_image_le
    omega

/-- Upper bound: a vertex cover gives a port set with exactly one port per edge. -/
theorem ports_of_cover (C : Finset V) (hC : IsVC H C) :
    ∃ P : Ports H, (bare H P) = ∅ ∧ P.card ≤ H.edgeFinset.card ∧ (unpaid H P).card ≤ C.card := by
  classical
  -- choose for each edge a dart leaving a vertex outside `C` if there is one
  have hch : ∀ e ∈ H.edgeFinset, ∃ d : H.Dart, d.edge = e ∧ ((∃ u ∈ e, u ∉ C) → d.fst ∉ C) := by
    intro e he
    induction e with | _ u v =>
    have huv : H.Adj u v := by simpa using he
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · refine ⟨⟨(u, v), huv⟩, rfl, ?_⟩
        rintro ⟨w, hw, hwC⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> contradiction
      · exact ⟨⟨(v, u), huv.symm⟩, Sym2.eq_swap, fun _ => hv⟩
    · exact ⟨⟨(u, v), huv⟩, rfl, fun _ => hu⟩
  choose f hf1 hf2 using hch
  refine ⟨H.edgeFinset.attach.image fun e => f e.1 e.2, ?_, ?_, ?_⟩
  · refine filter_eq_empty_iff.mpr fun e he hcon => ?_
    exact hcon (f e he) (mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩) (hf1 e he)
  · exact card_image_le.trans (by simp)
  · refine card_le_card fun u hu => ?_
    obtain ⟨d, rfl, hd⟩ := (mem_filter.mp hu).2
    by_contra hdC
    have he : d.edge ∈ H.edgeFinset := by simp
    have h1 := hf2 _ he ⟨d.fst, Sym2.mem_iff.mpr (Or.inl rfl), hdC⟩
    have h2 : (f _ he) = d ∨ (f _ he) = d.symm := (SimpleGraph.dart_edge_eq_iff _ _).mp (hf1 _ he)
    rcases h2 with h2 | h2
    · exact hd (mem_image.mpr ⟨⟨_, he⟩, mem_attach _ _, h2⟩)
    · rw [h2] at h1
      rcases hC _ _ d.adj with h | h
      · exact hdC h
      · exact h1 h

/-- **Theorems A, A′ (value of the reduction).** Over port sets touching every edge, the least cost is
`Σ c₀ + |E(H)| + VC(H)`. -/
theorem reduction_value (c₀ : V → ℕ) (k : ℕ) :
    (∃ P : Ports H, bare H P = ∅ ∧ cost H c₀ P ≤ ∑ u, c₀ u + H.edgeFinset.card + k) ↔
      ∃ C, IsVC H C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨P, hb, hP⟩
    obtain ⟨C, hC, h⟩ := cover_of_ports H P
    rw [hb, card_empty] at h
    exact ⟨C, hC, by unfold cost at hP; omega⟩
  · rintro ⟨C, hC, hk⟩
    obtain ⟨P, hb, h1, h2⟩ := ports_of_cover H C hC
    exact ⟨P, hb, by unfold cost; omega⟩

/-- **Theorem A″ (value of the reduction).** With triangle strips every edge costs `1 + [no port chosen]`,
and the least cost is `Σ c₀ + 2|E(H)| + VC(H)`. -/
theorem reduction_value_strip (c₀ : V → ℕ) (k : ℕ) :
    (∃ P : Ports H, cost H c₀ P + (H.edgeFinset.card + (bare H P).card)
        ≤ ∑ u, c₀ u + 2 * H.edgeFinset.card + k) ↔ ∃ C, IsVC H C ∧ C.card ≤ k := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨C, hC, h⟩ := cover_of_ports H P
    exact ⟨C, hC, by unfold cost at hP; omega⟩
  · rintro ⟨C, hC, hk⟩
    obtain ⟨P, hb, h1, h2⟩ := ports_of_cover H C hC
    exact ⟨P, by rw [hb, card_empty]; unfold cost; omega⟩

/-! ### Gadget tables -/

/-- A gadget: vertices `0..n-1`, edges, heavy edges, ports (indices into `edges`). -/
structure Gadget where
  n : ℕ
  edges : List (ℕ × ℕ)
  heavy : List ℕ
  ports : List ℕ

def Gadget.idx (U : Gadget) (u v : ℕ) : Option ℕ :=
  U.edges.findIdx? fun e => e == (u, v) || e == (v, u)

/-- All simple paths with `k+1` vertices whose first vertex (kept last in the list) is the smallest,
each with the list of its edge indices. -/
def Gadget.paths (U : Gadget) : ℕ → List (List ℕ × List ℕ)
  | 0 => (List.range U.n).map fun s => ([s], [])
  | k + 1 => (U.paths k).flatMap fun (p, es) => (List.range U.n).filterMap fun v =>
      if p.getLast?.getD 0 < v ∧ v ∉ p then
        (U.idx (p.head?.getD 0) v).map fun i => (v :: p, i :: es) else none

/-- Edge sets of all cycles with at most `m` edges (each listed once per direction). -/
def Gadget.cycles (U : Gadget) (m : ℕ) : List (List ℕ) :=
  (List.range (m + 1)).flatMap fun k => if k < 3 then [] else
    (U.paths (k - 1)).filterMap fun (p, es) =>
      (U.idx (p.head?.getD 0) (p.getLast?.getD 0)).map fun i => i :: es

/-- Broken cycles for `L`: one heavy edge and at most `L` light edges. -/
def Gadget.broken (U : Gadget) (L : ℕ) : List (List ℕ) :=
  (U.cycles (L + 1)).filter fun c => (c.filter (· ∈ U.heavy)).length == 1

/-- Some `k` non-port edges meet every broken cycle that avoids `P` (`io`: in a light edge). -/
def Gadget.hit (U : Gadget) (L : ℕ) (io : Bool) (P : List ℕ) (k : ℕ) : Bool :=
  let need := ((U.broken L).filter fun c => c.all (· ∉ P)).map fun c =>
    c.filter fun i => i ∉ U.ports && !(io && i ∈ U.heavy)
  let univ := (List.range U.edges.length).filter fun i => i ∉ U.ports && !(io && i ∈ U.heavy)
  (univ.sublistsLen k).any fun S => need.all fun c => c.any (· ∈ S)

/-- Cost condition `g(P) = c₀ + [P ≠ all ports]`, for all port sets `P`. -/
def Gadget.good (U : Gadget) (L : ℕ) (io : Bool) (c₀ : ℕ) : Bool :=
  U.ports.sublists.all fun P =>
    let g := c₀ + if P.length = U.ports.length then 0 else 1
    U.hit L io P g && (g == 0 || !U.hit L io P (g - 1))

def tri : Gadget := ⟨3, [(0,1),(1,2),(2,0)], [2], [1]⟩
def theta : Gadget := ⟨4, [(0,1),(1,2),(2,0),(0,3),(3,1)], [2,3], [1,4]⟩
def d3L4 : Gadget := ⟨7, [(0,1),(0,2),(0,4),(0,5),(1,2),(2,3),(2,6),(3,4),(4,5),(4,6)], [9], [7,1,2]⟩
def d3L5 : Gadget := ⟨7, [(0,1),(0,2),(0,5),(0,6),(1,2),(1,4),(1,5),(2,3),(2,6),(3,4)], [6], [0,1,4]⟩
def d3L3MR : Gadget :=
  ⟨7, [(0,1),(0,2),(0,3),(0,4),(0,6),(1,4),(2,3),(2,4),(2,5),(4,5),(4,6)], [0,1,5], [7,3,6]⟩
def d3L3IO : Gadget :=
  ⟨8, [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,4),(1,5),(1,7),(2,7),(4,5),(4,6),(4,7),(6,7)],
    [3,4,7,11], [6,1,0]⟩
def d3L2MR : Gadget :=
  ⟨7, [(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(3,5),(3,6),(4,6),(5,6)],
    [1,2,3,6,10], [8,7,0]⟩

/-- Degrees 1 and 2 work for every `L` from 2 on (they have no cycle with more than 4 edges). -/
theorem small_gadgets : ([2,3,4].all fun L => tri.good L false 0 && tri.good L true 0 &&
    theta.good L false 0 && theta.good L true 0) = true := by decide +kernel
theorem gadget_L4 : (d3L4.good 4 false 0 && d3L4.good 4 true 0) = true := by decide +kernel
theorem gadget_L5 : (d3L5.good 5 false 0 && d3L5.good 5 true 0) = true := by decide +kernel
theorem gadget_L3_MR : d3L3MR.good 3 false 0 = true := by decide +kernel
theorem gadget_L3_IOMR : d3L3IO.good 3 true 2 = true := by decide +kernel
theorem gadget_L2_MR : d3L2MR.good 2 false 2 = true := by decide +kernel

/-! The family `U_L`, `L ≥ 6`, as a multigraph on `a,b,c,d,x = 0..4` whose edges are paths:
`(ends, heavy count, light count without the `L-4` part)`; edge 6 has `L - 4` light edges. -/
def UL : List ((ℕ × ℕ) × ℕ × ℕ) :=
  [((0,1),0,1), ((1,2),0,1), ((2,3),0,1), ((3,4),1,0), ((4,0),0,1), ((1,2),0,2), ((2,3),0,0), ((3,0),1,2)]

def deg (S : List ℕ) (v : ℕ) : ℕ :=
  (S.filter fun i => match UL[i]? with | some ((a, b), _) => a == v || b == v | none => false).length
def heavyOf (S : List ℕ) : ℕ := (S.map fun i => match UL[i]? with | some (_, h, _) => h | none => 0).sum
def lightOf (S : List ℕ) : ℕ := (S.map fun i => match UL[i]? with | some (_, _, l) => l | none => 0).sum
/-- Nonempty 2-regular edge sets; on 5 vertices with this skeleton these are the cycles and, a priori,
disjoint unions of cycles, so checking all of them is only stronger for (R1). -/
def cyclesUL : List (List ℕ) :=
  (List.range 8).sublists.filter fun S => S ≠ [] && (List.range 5).all fun v => deg S v == 0 || deg S v == 2
def lightL (L : ℕ) (S : List ℕ) : ℕ := lightOf S + if 6 ∈ S then L - 4 else 0

/-- (R1): every broken cycle of `U_L` contains `e_U = ab` (edge 0) and a port (edges 1, 2, 4). -/
theorem UL_R1 (L : ℕ) (hL : 6 ≤ L) : ∀ S ∈ cyclesUL, heavyOf S = 1 → lightL L S ≤ L →
    0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S ∨ 4 ∈ S) := by
  have h : ∀ S ∈ cyclesUL, heavyOf S = 1 → (6 ∈ S → lightOf S ≤ 4) →
      0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S ∨ 4 ∈ S) := by decide +kernel
  intro S hS h1 h2
  refine h S hS h1 fun h6 => ?_
  simp only [lightL, h6, if_true] at h2; omega

/-- (R2): each port lies in a broken cycle through `ab` with no other port. -/
theorem UL_R2 (L : ℕ) (hL : 6 ≤ L) : ∀ p ∈ [1, 2, 4], ∃ S ∈ cyclesUL, heavyOf S = 1 ∧ lightL L S ≤ L ∧
    0 ∈ S ∧ ∀ q ∈ [1, 2, 4], q ∈ S ↔ q = p := by
  have h : ∀ p ∈ [1, 2, 4], ∃ S ∈ cyclesUL, heavyOf S = 1 ∧ lightOf S ≤ (if 6 ∈ S then 4 else 6) ∧
    0 ∈ S ∧ ∀ q ∈ [1, 2, 4], q ∈ S ↔ q = p := by decide +kernel
  intro p hp
  obtain ⟨S, hS, h1, h2, h3⟩ := h p hp
  refine ⟨S, hS, h1, ?_, h3⟩
  unfold lightL
  split_ifs at h2 ⊢ <;> omega

end Gilbert.Bivalued

#print axioms Gilbert.Bivalued.reduction_value
#print axioms Gilbert.Bivalued.reduction_value_strip
#print axioms Gilbert.Bivalued.gadget_L3_IOMR
#print axioms Gilbert.Bivalued.UL_R1
#print axioms Gilbert.Bivalued.UL_R2
#eval (Gilbert.Bivalued.d3L4.broken 4).length
