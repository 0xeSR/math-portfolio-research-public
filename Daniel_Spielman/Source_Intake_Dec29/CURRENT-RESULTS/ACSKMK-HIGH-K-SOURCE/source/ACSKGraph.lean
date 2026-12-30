import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace ACSKGraph
open Finset
open scoped BigOperators
noncomputable section

/-- Explicit vertices: two heavy cliques, two low-degree pivots and leaves. -/
inductive V (N P : ℕ) where
  | u | v
  | h (i : Fin N) | j (i : Fin N)
  | pad (i : Fin P)
deriving DecidableEq, Fintype

abbrev CE (N : ℕ) := { e : Sym2 (Fin N) // ¬ e.IsDiag }

/-- The edge family is a disjoint sum of the two complete simple graphs
and the distinguished spokes, bridge, and padding edges. -/
abbrev E (N q k P : ℕ) :=
  CE N ⊕ CE N ⊕ Fin q ⊕ Fin k ⊕ Unit ⊕ Fin (3*k) ⊕ Unit ⊕ Fin P

def padding (N q k : ℕ) := N - (4*k+q+2)

def vertexEquiv (N P : ℕ) : V N P ≃ Unit ⊕ Unit ⊕ Fin N ⊕ Fin N ⊕ Fin P where
  toFun
    | .u => .inl ()
    | .v => .inr (.inl ())
    | .h i => .inr (.inr (.inl i))
    | .j i => .inr (.inr (.inr (.inl i)))
    | .pad i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl _ => .u
    | .inr (.inl _) => .v
    | .inr (.inr (.inl i)) => .h i
    | .inr (.inr (.inr (.inl i))) => .j i
    | .inr (.inr (.inr (.inr i))) => .pad i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

lemma graph_card (N P : ℕ) : Fintype.card (V N P) = 2*N+P+2 := by
  rw [Fintype.card_congr (vertexEquiv N P)]
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
  omega

lemma clique_card (N : ℕ) : Fintype.card (CE N) = N.choose 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

lemma two_clique_card (N : ℕ) : 2*(N.choose 2) = N*(N-1) := by
  induction N with
  | zero => decide
  | succ n ih =>
    have hh : (n+1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
    rw [hh, Nat.mul_add, ih]
    cases n <;> simp <;> ring

lemma edge_card (N q k P : ℕ) :
    Fintype.card (E N q k P) = N*(N-1)+4*k+q+2+P := by
  simp only [E, Fintype.card_sum, clique_card, Fintype.card_fin, Fintype.card_unit]
  rw [← two_clique_card]
  omega

lemma padded_edge_card (N q k : ℕ) (h : 4*k+q+2 ≤ N) :
    Fintype.card (E N q k (padding N q k)) = N*(N-1)+N := by
  rw [edge_card, padding]; omega

/-- Actual endpoints; the disjoint H ranges [0,q), [q,q+k), and
[q+k,q+4k) provide all distinct exceptional, ordinary and anchor vertices. -/
def endpoint (N q k P : ℕ) (hN : q+4*k < N) : E N q k P → Sym2 (V N P)
  | .inl e => Sym2.map V.h e.1
  | .inr (.inl e) => Sym2.map V.j e.1
  | .inr (.inr (.inl i)) => s(V.u,V.h ⟨i.val, by omega⟩)
  | .inr (.inr (.inr (.inl i))) => s(V.u,V.h ⟨q+i.val, by omega⟩)
  | .inr (.inr (.inr (.inr (.inl _)))) => s(V.u,V.v)
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => s(V.v,V.h ⟨q+k+i.val, by omega⟩)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => s(V.v,V.j ⟨0, by omega⟩)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => s(V.h ⟨0,by omega⟩,V.pad i)

def weight (N q k P : ℕ) (M : ℝ) : E N q k P → ℝ
  | .inl _ => M
  | .inr (.inl _) => M
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 2
  | .inr (.inr (.inr (.inr (.inl _)))) => 2
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => (101/100:ℝ)/k
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => 1

def onJ {N P : ℕ} : V N P → ℝ
  | .j _ => 1
  | _ => 0

def atU {N P : ℕ} : V N P → ℝ
  | .u => 1
  | _ => 0

def energyEdge {N P : ℕ} (x : V N P → ℝ) : Sym2 (V N P) → ℝ :=
  Sym2.lift ⟨fun i j => (x i-x j)^2, by intro i j; ring⟩

@[simp] lemma energyEdge_mk {N P : ℕ} (x : V N P → ℝ) (i j : V N P) :
    energyEdge x s(i,j) = (x i-x j)^2 := rfl

def energy (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) (x : V N P → ℝ) : ℝ :=
  ∑ e : E N q k P, weight N q k P M e * energyEdge x (endpoint N q k P hN e)

@[simp] lemma onJ_h_clique {N P : ℕ} (e : Sym2 (Fin N)) :
    energyEdge (onJ (N := N) (P := P)) (Sym2.map V.h e) = 0 := by
  induction e using Sym2.ind with
  | _ i j => simp [onJ, Sym2.map_mk]
@[simp] lemma onJ_j_clique {N P : ℕ} (e : Sym2 (Fin N)) :
    energyEdge (onJ (N := N) (P := P)) (Sym2.map V.j e) = 0 := by
  induction e using Sym2.ind with
  | _ i j => simp [onJ, Sym2.map_mk]
@[simp] lemma atU_h_clique {N P : ℕ} (e : Sym2 (Fin N)) :
    energyEdge (atU (N := N) (P := P)) (Sym2.map V.h e) = 0 := by
  induction e using Sym2.ind with
  | _ i j => simp [atU, Sym2.map_mk]
@[simp] lemma atU_j_clique {N P : ℕ} (e : Sym2 (Fin N)) :
    energyEdge (atU (N := N) (P := P)) (Sym2.map V.j e) = 0 := by
  induction e using Sym2.ind with
  | _ i j => simp [atU, Sym2.map_mk]

theorem original_cut (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) :
    energy N q k P hN M onJ = (101/100:ℝ)/k := by
  simp [energy,Fintype.sum_sum_type,weight,endpoint,onJ]

theorem original_anchor (N q k P : ℕ) (hN : q+4*k<N) (M : ℝ) :
    energy N q k P hN M atU = q+2*((k:ℝ)+1) := by
  simp [energy,Fintype.sum_sum_type,weight,endpoint,atU]
  ring


def tag {N P : ℕ} : V N P → ℕ
  | .u => 0
  | .v => 1
  | .h _ => 2
  | .j _ => 3
  | .pad _ => 4

@[simp] lemma tag_h_clique {N P : ℕ} (e : Sym2 (Fin N)) :
    Sym2.map (tag (N := N) (P := P)) (Sym2.map V.h e) = s(2,2) :=
  Sym2.ind (by intro i j; rfl) e
@[simp] lemma tag_j_clique {N P : ℕ} (e : Sym2 (Fin N)) :
    Sym2.map (tag (N := N) (P := P)) (Sym2.map V.j e) = s(3,3) :=
  Sym2.ind (by intro i j; rfl) e

theorem no_loop (N q k P : ℕ) (hN : q+4*k<N) (e : E N q k P) :
    ¬ (endpoint N q k P hN e).IsDiag := by
  rcases e with a | a | a | a | a | a | a | a
  · obtain ⟨a,ha⟩ := a
    induction a using Sym2.ind with
    | _ i j => simpa [endpoint,Sym2.mk_isDiag_iff] using ha
  · obtain ⟨a,ha⟩ := a
    induction a using Sym2.ind with
    | _ i j => simpa [endpoint,Sym2.mk_isDiag_iff] using ha
  all_goals simp [endpoint,Sym2.mk_isDiag_iff]

theorem endpoint_injective (N q k P : ℕ) (hN : q+4*k<N) :
    Function.Injective (endpoint N q k P hN) := by
  intro e f heq
  rcases e with a | a | a | a | a | a | a | a <;>
    rcases f with b | b | b | b | b | b | b | b
  all_goals have ht := congrArg (Sym2.map tag) heq
  all_goals try simp only [endpoint] at ht
  all_goals try simp only [tag_h_clique,tag_j_clique,Sym2.map_mk] at ht
  all_goals try simp only [tag,Sym2.eq_iff] at ht
  all_goals try norm_num at ht
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl]
  all_goals simp only [endpoint] at heq
  all_goals first
  | apply Subtype.ext
    exact Sym2.map.injective (by intro i j hij; injection hij) heq
  | exact Subsingleton.elim _ _
  | simp [Sym2.eq_iff,Fin.ext_iff] at heq
    first | exact heq | apply Fin.ext; omega | omega
  | contradiction

theorem weight_pos (N q k P : ℕ) (M : ℝ) (hM : 0<M) (hk : 0<k) (e : E N q k P) :
    0 < weight N q k P M e := by
  rcases e with e|e|e|e|e|e|e|e <;> simp [weight,hM,Nat.cast_pos,hk]

/-- Original support count (all original edge tags represent distinct unordered edges). -/
def incident (N q k P : ℕ) (hN : q+4*k<N) (z : V N P) : ℕ :=
  ∑ e : E N q k P, if z ∈ endpoint N q k P hN e then 1 else 0


lemma degree_u (N q k P : ℕ) (hN : q+4*k<N) :
    incident N q k P hN V.u = q+k+1 := by
  simp [incident,Fintype.sum_sum_type,endpoint,Sym2.mem_map,Sym2.mem_iff]
  omega
  
lemma degree_v (N q k P : ℕ) (hN : q+4*k<N) :
    incident N q k P hN V.v = 3*k+2 := by
  simp [incident,Fintype.sum_sum_type,endpoint,Sym2.mem_map,Sym2.mem_iff]
  omega

lemma degree_pad (N q k P : ℕ) (hN : q+4*k<N) (i : Fin P) :
    incident N q k P hN (V.pad i) = 1 := by
  simp [incident,Fintype.sum_sum_type,endpoint,Sym2.mem_map,Sym2.mem_iff]

lemma incident_card (N q k P : ℕ) (hN : q+4*k<N) (z : V N P) :
    incident N q k P hN z = Fintype.card {e : E N q k P // z ∈ endpoint N q k P hN e} := by
  classical
  rw [Fintype.card_subtype]
  simp [incident]

lemma card_ne_fin (N : ℕ) (i : Fin N) :
    Fintype.card {t : Fin N // t ≠ i} = N-1 := by
  classical
  rw [Fintype.card_subtype_compl (fun t : Fin N => t=i)]
  simp

theorem degree_h_lower (N q k P : ℕ) (hN : q+4*k<N) (i : Fin N) :
    N-1 ≤ incident N q k P hN (.h i) := by
  classical
  rw [incident_card,←card_ne_fin N i]
  let f : {t : Fin N // t ≠ i} → {e : E N q k P // V.h i ∈ endpoint N q k P hN e} :=
    fun t => ⟨Sum.inl ⟨s(i,t.1), by simpa [Sym2.mk_isDiag_iff,ne_comm] using t.2⟩,
      by simp [endpoint,Sym2.mem_iff]⟩
  apply Fintype.card_le_of_injective f
  intro a b hab
  have h := congrArg Subtype.val hab
  simp only [f,Sum.inl.injEq,Subtype.mk.injEq,Sym2.eq_iff] at h
  apply Subtype.ext
  rcases h with h|h
  · exact h.2
  · exact h.2.trans h.1

theorem degree_j_lower (N q k P : ℕ) (hN : q+4*k<N) (i : Fin N) :
    N-1 ≤ incident N q k P hN (.j i) := by
  classical
  rw [incident_card,←card_ne_fin N i]
  let f : {t : Fin N // t ≠ i} → {e : E N q k P // V.j i ∈ endpoint N q k P hN e} :=
    fun t => ⟨Sum.inr (Sum.inl ⟨s(i,t.1), by simpa [Sym2.mk_isDiag_iff,ne_comm] using t.2⟩),
      by simp [endpoint,Sym2.mem_iff]⟩
  apply Fintype.card_le_of_injective f
  intro a b hab
  have h := congrArg Subtype.val hab
  simp only [f,Sum.inr.injEq,Sum.inl.injEq,Subtype.mk.injEq,Sym2.eq_iff] at h
  apply Subtype.ext
  rcases h with h|h
  · exact h.2
  · exact h.2.trans h.1

theorem graph_size_bound (N q k : ℕ) :
    Fintype.card (V N (padding N q k)) ≤ 3*N+2 := by
  rw [graph_card,padding]
  omega

/-- No leaf can be skipped by a factor-two support-degree pivot rule
until only the two nonleaf low-degree vertices and heavy cliques remain. -/
theorem leaf_forced (N q k P : ℕ) (hN : q+4*k<N)
    (hk : 3≤k) (hlarge : 4≤N) (i : Fin P) (z : V N P)
    (hchoice : incident N q k P hN z ≤ 2*incident N q k P hN (.pad i)) :
    ∃ j, z = .pad j := by
  rw [degree_pad] at hchoice
  cases z with
  | u => rw [degree_u] at hchoice; omega
  | v => rw [degree_v] at hchoice; omega
  | h j => have h := degree_h_lower N q k P hN j; omega
  | j j => have h := degree_j_lower N q k P hN j; omega
  | pad j => exact ⟨j,rfl⟩

/-- After leaves are removed, no other vertex may replace u as the next pivot. -/
theorem u_forced (N q k : ℕ) (hN : q+4*k<N)
    (hk : 2*q<k) (hlarge : 2*(q+k+1)<N-1) (z : V N 0)
    (hchoice : incident N q k 0 hN z ≤ 2*incident N q k 0 hN .u) :
    z = .u := by
  rw [degree_u] at hchoice
  cases z with
  | u => rfl
  | v => rw [degree_v] at hchoice; omega
  | h j => have h := degree_h_lower N q k 0 hN j; omega
  | j j => have h := degree_j_lower N q k 0 hN j; omega
  | pad j => exact Fin.elim0 j

/-- The explicit post-u support bound counts the 3k anchors, bridge,
and at most q+k neighbors introduced by u's elimination. Hence v is forced
if these are the only remaining low-degree neighbors. -/
theorem v_forced_of_bounds (N q k : ℕ)
    (deg : V N 0 → ℕ) (hv : deg .v ≤ 4*k+q+1)
    (hH : ∀ i, N-1 ≤ deg (.h i)) (hJ : ∀ i, N-1 ≤ deg (.j i))
    (hlarge : 2*(4*k+q+1)<N-1) (z : V N 0) (hu : z ≠ .u)
    (hchoice : deg z ≤ 2*deg .v) : z = .v := by
  cases z with
  | u => contradiction
  | v => rfl
  | h j => have h := hH j; omega
  | j j => have h := hJ j; omega
  | pad j => exact Fin.elim0 j


/-- Counting each original edge as k copies simply scales incidence. -/
def multiIncident (N q k P : ℕ) (hN : q+4*k<N) (z : V N P) : ℕ :=
  ∑ e : E N q k P, if z ∈ endpoint N q k P hN e then k else 0

theorem multiIncident_eq (N q k P : ℕ) (hN : q+4*k<N) (z : V N P) :
    multiIncident N q k P hN z = k * incident N q k P hN z := by
  unfold multiIncident incident
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  split_ifs <;> simp

theorem leaf_forced_multi (N q k P : ℕ) (hN : q+4*k<N)
    (hk : 3≤k) (hlarge : 4≤N) (i : Fin P) (z : V N P)
    (hchoice : multiIncident N q k P hN z ≤ 2*multiIncident N q k P hN (.pad i)) :
    ∃ j, z = .pad j := by
  simp only [multiIncident_eq] at hchoice
  apply leaf_forced N q k P hN hk hlarge i z
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm] using hchoice) (by omega)

theorem u_forced_multi (N q k : ℕ) (hN : q+4*k<N)
    (hk0:0<k) (hk : 2*q<k) (hlarge : 2*(q+k+1)<N-1) (z : V N 0)
    (hchoice : multiIncident N q k 0 hN z ≤ 2*multiIncident N q k 0 hN .u) :
    z = .u := by
  simp only [multiIncident_eq] at hchoice
  apply u_forced N q k hN hk hlarge z
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm] using hchoice) hk0

/-- v's post-u multi-degree upper bound: 3k+1 original groups each
of multiplicity k, plus at most k(q+k+1) fill copies. -/
theorem v_forced_multi_of_bounds (N q k : ℕ) (hk0 : 0<k)
    (deg : V N 0 → ℕ) (hv : deg .v ≤ k*(4*k+q+2))
    (hH : ∀ i, k*(N-1) ≤ deg (.h i)) (hJ : ∀ i, k*(N-1) ≤ deg (.j i))
    (hlarge : 2*(4*k+q+2)<N-1) (z : V N 0) (hu : z ≠ .u)
    (hchoice : deg z ≤ 2*deg .v) : z = .v := by
  have hstrict : 2*(k*(4*k+q+2)) < k*(N-1) := by
    simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left hlarge hk0
  cases z with
  | u => contradiction
  | v => rfl
  | h j => have h := hH j; omega
  | j j => have h := hJ j; omega
  | pad j => exact Fin.elim0 j


def edges (N q k P : ℕ) (hN : q+4*k<N) : Finset (Sym2 (V N P)) :=
  univ.image (endpoint N q k P hN)

def supportGraph (N q k P : ℕ) (hN : q+4*k<N) : SimpleGraph (V N P) :=
  SimpleGraph.fromEdgeSet (edges N q k P hN : Set (Sym2 (V N P)))

theorem edges_card (N q k P : ℕ) (hN : q+4*k<N) :
    (edges N q k P hN).card = N*(N-1)+4*k+q+2+P := by
  rw [edges, Finset.card_image_of_injective _ (endpoint_injective N q k P hN),
    Finset.card_univ, edge_card]

theorem support_edges (N q k P : ℕ) (hN : q+4*k<N) :
    (supportGraph N q k P hN).edgeSet = (edges N q k P hN : Set _) := by
  unfold supportGraph
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_diff,Finset.mem_coe,Sym2.mem_diagSet]
  constructor
  · exact And.left
  · intro he
    refine ⟨he, ?_⟩
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp he
    exact no_loop N q k P hN t

theorem simple_edge_card (N q k P : ℕ) (hN : q+4*k<N) :
    (supportGraph N q k P hN).edgeFinset.card = N*(N-1)+4*k+q+2+P := by
  have h : (supportGraph N q k P hN).edgeFinset = edges N q k P hN := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    rw [support_edges]
    rfl
  rw [h,edges_card]

theorem actual_padded_edges (N q k : ℕ) (h : 4*k+q+2≤N) :
    (supportGraph N q k (padding N q k) (by omega)).edgeFinset.card = N*(N-1)+N := by
  rw [simple_edge_card,padding];omega

lemma adj_of_edge (N q k P : ℕ) (hN : q+4*k<N)
    (e : E N q k P) (x y : V N P) (h : endpoint N q k P hN e = s(x,y)) :
    (supportGraph N q k P hN).Adj x y := by
  unfold supportGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨Finset.mem_image.mpr ⟨e,mem_univ e,h⟩, ?_⟩
  intro he
  subst y
  have hd := no_loop N q k P hN e
  rw [h,Sym2.mk_isDiag_iff] at hd
  exact hd rfl

theorem support_connected (N q k P : ℕ) (hN : q+4*k<N) (hk : 0<k) :
    (supportGraph N q k P hN).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨V.v, ?_⟩
  let G := supportGraph N q k P hN
  let anchor : Fin N := ⟨q+k,by omega⟩
  let j0 : Fin N := ⟨0,by omega⟩
  have hA : G.Adj .v (.h anchor) := by
    apply adj_of_edge N q k P hN
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨0,by omega⟩))))))
    rfl
  have hJ : G.Adj .v (.j j0) := by
    apply adj_of_edge N q k P hN
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    rfl
  have reachH : ∀ i : Fin N, G.Reachable .v (.h i) := by
    intro i
    by_cases hi : i=anchor
    · subst i; exact hA.reachable
    · have ha : G.Adj (.h anchor) (.h i) := by
        apply adj_of_edge N q k P hN (.inl ⟨s(anchor,i),by simpa [Sym2.mk_isDiag_iff,ne_comm] using hi⟩)
        rfl
      exact hA.reachable.trans ha.reachable
  have reachJ : ∀ i : Fin N, G.Reachable .v (.j i) := by
    intro i
    by_cases hi : i=j0
    · subst i; exact hJ.reachable
    · have ha : G.Adj (.j j0) (.j i) := by
        apply adj_of_edge N q k P hN (.inr (.inl ⟨s(j0,i),by simpa [Sym2.mk_isDiag_iff,ne_comm] using hi⟩))
        rfl
      exact hJ.reachable.trans ha.reachable
  intro z
  change G.Reachable .v z
  cases z with
  | v => exact SimpleGraph.Reachable.refl _
  | u =>
    have h : G.Adj .u .v := by
      apply adj_of_edge N q k P hN
        (.inr (.inr (.inr (.inr (.inl ())))))
      rfl
    exact h.symm.reachable
  | h i => exact reachH i
  | j i => exact reachJ i
  | pad i =>
    let i0 : Fin N := ⟨0,by omega⟩
    have hp : G.Adj (.h i0) (.pad i) := by
      apply adj_of_edge N q k P hN
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))
      rfl
    exact (reachH i0).trans hp.reachable

#print axioms actual_padded_edges
#print axioms support_connected

#print axioms endpoint_injective
#print axioms no_loop
#print axioms padded_edge_card
#print axioms graph_size_bound
#print axioms weight_pos
#print axioms original_cut
#print axioms original_anchor
#print axioms degree_u
#print axioms degree_v
#print axioms degree_pad
#print axioms degree_h_lower
#print axioms degree_j_lower
#print axioms leaf_forced
#print axioms u_forced
#print axioms v_forced_of_bounds
#print axioms multiIncident_eq
#print axioms leaf_forced_multi
#print axioms u_forced_multi
#print axioms v_forced_multi_of_bounds
end
end ACSKGraph
