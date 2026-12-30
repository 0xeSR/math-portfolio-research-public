import LocalLaw.HomogeneousCavityBall
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! Actual finite nonbacktracking recurrence and return-walk trace bound.
The NB counts are recursive exact counts of vertex sequences with immediate
reversals excluded. The positive expansion avoids integer subtraction and
does not assume the ambient graph is a tree. -/
noncomputable section
open scoped BigOperators
open LocalLaw
namespace Vu.DefectNBWalkTrace

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

/-- Number of length-k nonbacktracking continuations from b, with preceding
vertex a, ending exactly at v. Each recursive summand is a distinct choice
of the next vertex in the actual graph. -/
def nbTail (G : SimpleGraph V) : ℕ → V → V → V → ℕ
  | 0, _, b, v => if b = v then 1 else 0
  | k+1, a, b, v => ∑ w ∈ (G.neighborFinset b).erase a, nbTail G k b w v

def nbMatrix (G : SimpleGraph V) : ℕ → Matrix V V ℕ
  | 0 => 1
  | k+1 => fun u v => ∑ b ∈ G.neighborFinset u, nbTail G k u b v

@[simp] theorem nbMatrix_zero (G : SimpleGraph V) : nbMatrix G 0 = 1 := rfl

@[simp] theorem nbMatrix_one (G : SimpleGraph V) : nbMatrix G 1 = G.adjMatrix ℕ := by
  ext u v
  change (∑ b ∈ G.neighborFinset u, if b = v then 1 else 0) = _
  simp [SimpleGraph.adjMatrix_apply]

/-- The exact contribution of paths whose first possible continuation
reverses the initial edge. -/
theorem backtrack_split (G : SimpleGraph V) (k : ℕ) (u v : V) :
    (G.adjMatrix ℕ * nbMatrix G (k+1)) u v =
      nbMatrix G (k+2) u v + ∑ b ∈ G.neighborFinset u, nbTail G k b u v := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  simp only [nbMatrix, nbTail]
  -- Do not unfold recursive tail k itself.
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  have hbu : u ∈ G.neighborFinset b :=
    (G.mem_neighborFinset b u).mpr (((G.mem_neighborFinset u b).mp hb).symm)
  exact ((G.neighborFinset b).sum_erase_add (fun c => nbTail G k b c v) hbu).symm

/-- For continuation length at least one, the returning edge can have any
predecessor except the new continuation vertex, exactly d−1 choices. -/
theorem backtrack_tail_sum (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (k : ℕ) (u v : V) :
    (∑ b ∈ G.neighborFinset u, nbTail G (k+1) b u v) =
      (d-1) * nbMatrix G (k+1) u v := by
  simp only [nbTail, nbMatrix]
  calc
    _ = ∑ b ∈ G.neighborFinset u, ∑ c ∈ G.neighborFinset u,
          if c ≠ b then nbTail G k u c v else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.filter_ne', Finset.sum_filter]
    _ = ∑ c ∈ G.neighborFinset u, ∑ b ∈ G.neighborFinset u,
          if c ≠ b then nbTail G k u c v else 0 := by rw [Finset.sum_comm]
    _ = ∑ c ∈ G.neighborFinset u, (d-1) * nbTail G k u c v := by
      apply Finset.sum_congr rfl
      intro c hc
      have hfun : (fun b : V => if c ≠ b then nbTail G k u c v else 0) =
          (fun b : V => if b ≠ c then nbTail G k u c v else 0) := by
        funext b
        by_cases h : b = c
        · simp [h]
        · simp [h,Ne.symm h]
      rw [hfun, ← Finset.sum_filter, Finset.filter_ne', Finset.sum_const,
        Finset.card_erase_of_mem hc, SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq u]
      simp only [Nat.nsmul_eq_mul]
    _ = _ := by rw [Finset.mul_sum]

theorem nb_recurrence_one (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d) :
    G.adjMatrix ℕ * nbMatrix G 1 = nbMatrix G 2 + d • nbMatrix G 0 := by
  ext u v
  rw [backtrack_split]
  simp only [nbTail, nbMatrix, Matrix.add_apply, Matrix.smul_apply, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq u, Matrix.one_apply, Nat.nsmul_eq_mul]

theorem nb_recurrence (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (k : ℕ) :
    G.adjMatrix ℕ * nbMatrix G (k+2) =
      nbMatrix G (k+3) + (d-1) • nbMatrix G (k+1) := by
  ext u v
  rw [backtrack_split G (k+1), backtrack_tail_sum G d hd]
  simp only [Matrix.add_apply, Matrix.smul_apply, Nat.nsmul_eq_mul]

/-- Positive radial expansion coefficients, kept as a list (repeated heights
are allowed). At height zero the one upward transition has coefficient 1;
from height one the downward coefficient is d; at greater height d−1. -/
def radialStep (d : ℕ) : ℕ × ℕ → List (ℕ × ℕ)
  | (0,c) => [(1,c)]
  | (1,c) => [(2,c),(0,d*c)]
  | (k+2,c) => [(k+3,c),(k+1,(d-1)*c)]

def radialWord (d : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(0,1)]
  | l+1 => (radialWord d l).flatMap (radialStep d)

def evalWord (G : SimpleGraph V) (w : List (ℕ × ℕ)) : Matrix V V ℕ :=
  (w.map fun p => p.2 • nbMatrix G p.1).sum

def zeroWeight (w : List (ℕ × ℕ)) : ℕ :=
  (w.map fun p => if p.1 = 0 then p.2 else 0).sum

def treeReturnCount (d l : ℕ) : ℕ := zeroWeight (radialWord d l)

theorem eval_radialStep (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (p : ℕ × ℕ) :
    evalWord G (radialStep d p) = G.adjMatrix ℕ * (p.2 • nbMatrix G p.1) := by
  rcases p with ⟨k,c⟩
  cases k with
  | zero =>
    simp only [radialStep,evalWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,nbMatrix_one,nbMatrix_zero]
    rw [Matrix.mul_smul, mul_one]
  | succ k =>
    cases k with
    | zero =>
      simp only [radialStep,evalWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      change c • nbMatrix G 2 + (d*c) • nbMatrix G 0 =
        G.adjMatrix ℕ * (c • nbMatrix G 1)
      rw [Matrix.mul_smul,nb_recurrence_one G d hd,nsmul_add,smul_smul,Nat.mul_comm d c]
    | succ k =>
      simp only [radialStep,evalWord,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      change c • nbMatrix G (k+3) + ((d-1)*c) • nbMatrix G (k+1) =
        G.adjMatrix ℕ * (c • nbMatrix G (k+2))
      rw [Matrix.mul_smul,nb_recurrence G d hd k,nsmul_add,smul_smul,Nat.mul_comm (d-1) c]

theorem eval_flatMap (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (w : List (ℕ × ℕ)) :
    evalWord G (w.flatMap (radialStep d)) = G.adjMatrix ℕ * evalWord G w := by
  induction w with
  | nil => simp [evalWord]
  | cons p w ih =>
    rw [List.flatMap_cons]
    have h : evalWord G (radialStep d p ++ w.flatMap (radialStep d)) =
        evalWord G (radialStep d p) + evalWord G (w.flatMap (radialStep d)) := by
      simp [evalWord]
    rw [h,eval_radialStep G d hd,ih]
    simp [evalWord, mul_add]

theorem adj_pow_radial_expansion (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (l : ℕ) :
    G.adjMatrix ℕ ^ l = evalWord G (radialWord d l) := by
  induction l with
  | zero => simp [radialWord,evalWord]
  | succ l ih => rw [pow_succ', ih, radialWord, eval_flatMap G d hd]

theorem radialStep_height (d : ℕ) (p q : ℕ × ℕ) (h : q ∈ radialStep d p) :
    q.1 ≤ p.1+1 := by
  rcases p with ⟨k,c⟩
  cases k with
  | zero => simp [radialStep] at h; simpa [h]
  | succ k =>
    cases k with
    | zero => simp [radialStep] at h; rcases h with h|h <;> simp [h]
    | succ k => simp [radialStep] at h; rcases h with h|h <;> simp [h]

theorem radialWord_height (d l : ℕ) (p : ℕ × ℕ) (h : p ∈ radialWord d l) : p.1 ≤ l := by
  induction l generalizing p with
  | zero => simp [radialWord] at h; simp [h]
  | succ l ih =>
    rw [radialWord] at h
    obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp h
    have h1 := radialStep_height d q p hp
    have h2 := ih q hq
    omega

theorem eval_diagonal_lower (G : SimpleGraph V) (w : List (ℕ × ℕ)) (v : V) :
    zeroWeight w ≤ evalWord G w v v := by
  induction w with
  | nil => simp [zeroWeight,evalWord]
  | cons p w ih =>
    simp only [zeroWeight,evalWord,List.map_cons,List.sum_cons,Matrix.add_apply,Matrix.smul_apply]
    apply Nat.add_le_add _ ih
    by_cases h : p.1=0
    · simp [h]
    · simp [h]

theorem eval_diagonal_eq (G : SimpleGraph V) (w : List (ℕ × ℕ)) (v : V)
    (hz : ∀ p ∈ w, 0 < p.1 → nbMatrix G p.1 v v = 0) :
    evalWord G w v v = zeroWeight w := by
  induction w with
  | nil => simp [zeroWeight,evalWord]
  | cons p w ih =>
    have hi : evalWord G w v v = zeroWeight w :=
      ih (fun p' hp' hpos => hz p' (List.mem_cons_of_mem _ hp') hpos)
    simp only [evalWord,zeroWeight,List.map_cons,List.sum_cons,Matrix.add_apply,Matrix.smul_apply]
    rw [show (w.map fun p => p.2 • nbMatrix G p.1).sum v v =
        (w.map fun p => if p.1=0 then p.2 else 0).sum from hi]
    by_cases hp : p.1=0
    · simp [hp]
    · simp [hp, hz p (List.mem_cons_self) (Nat.pos_of_ne_zero hp)]

theorem adj_pow_row_sum (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (l : ℕ) (u : V) :
    (∑ v : V, (G.adjMatrix ℕ ^ l) u v) = d ^ l := by
  induction l generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ l ih =>
    simp only [pow_succ',SimpleGraph.adjMatrix_mul_apply]
    rw [Finset.sum_comm]
    simp [ih, SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq, pow_succ, Nat.mul_comm]

/-- Outward nonbacktracking continuations from a rooted tree ball cannot
return to its center, since all subsequent vertices stay inside and every
non-parent neighbor increases the height by exactly one. -/
theorem tree_nbTail_zero (G : SimpleGraph V) (root : V) (R : ℕ)
    (ht : (graphBall G root R).IsTree) (k : ℕ) (a b : V)
    (hab : G.Adj a b) (ha : a ∈ graphBallVertices G root R)
    (hb : b ∈ graphBallVertices G root R)
    (hout : G.dist b root = G.dist a root + 1)
    (hbudget : G.dist b root + k ≤ R) : nbTail G k a b root = 0 := by
  induction k generalizing a b with
  | zero =>
    have hne : b ≠ root := by
      intro h
      subst b
      rw [SimpleGraph.dist_self] at hout
      omega
    simp [nbTail,hne]
  | succ k ih =>
    rw [nbTail]
    apply Finset.sum_eq_zero
    intro w hw
    have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (Finset.mem_erase.mp hw).2
    let a' : graphBallVertices G root R := ⟨a,ha⟩
    let b' : graphBallVertices G root R := ⟨b,hb⟩
    have hbne : b' ≠ cavityBallRoot G root R := by
      intro h
      have he : b = root := congrArg Subtype.val h
      subst b
      rw [SimpleGraph.dist_self] at hout
      omega
    have hwBall : w ∈ graphBallVertices G root R := by
      change G.edist root w ≤ (R : ℕ∞)
      calc
        _ ≤ G.edist root b + G.edist b w := G.edist_triangle
        _ = ((G.dist b root + 1 : ℕ) : ℕ∞) := by
          rw [show G.edist root b = (G.dist b root : ℕ∞) by
              rw [graphBall_center_edist G root R b',graphBall_center_distance],
            SimpleGraph.edist_eq_one_iff_adj.mpr hbw, Nat.cast_add,Nat.cast_one]
        _ ≤ _ := ENat.coe_le_coe.mpr (by omega)
    let w' : graphBallVertices G root R := ⟨w,hwBall⟩
    obtain ⟨parent,hparent, hpheight, hchildren⟩ := forest_parent_distance ht.IsAcyclic
      (cavityBallRoot G root R) b' (ht.isConnected.preconnected b' _) hbne
    have haParent : a' = parent := by
      by_cases hne : a' = parent
      · exact hne
      · exfalso
        have hh := hchildren a' (show (graphBall G root R).Adj b' a' from hab.symm) hne
        rw [graphBall_center_distance,graphBall_center_distance] at hh
        change G.dist a root = G.dist b root + 1 at hh
        omega
    have hwne : w' ≠ parent := by
      intro he
      apply hwa
      exact congrArg Subtype.val (he.trans haParent.symm)
    have hnew := hchildren w' (show (graphBall G root R).Adj b' w' from hbw) hwne
    rw [graphBall_center_distance,graphBall_center_distance] at hnew
    change G.dist w root = G.dist b root + 1 at hnew
    exact ih b w hbw hb hwBall hnew (by omega)

/-- Actual diagonal nonbacktracking count vanishes at a tree-ball center
for lengths at most its radius. -/
theorem tree_nbMatrix_diagonal_zero (G : SimpleGraph V) (root : V) (R k : ℕ)
    (ht : (graphBall G root R).IsTree) (hk : 0 < k) (hR : k ≤ R) :
    nbMatrix G k root root = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [nbMatrix]
    apply Finset.sum_eq_zero
    intro b hb
    have hab := (G.mem_neighborFinset root b).mp hb
    have hbBall : b ∈ graphBallVertices G root R := by
      change G.edist root b ≤ (R:ℕ∞)
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hab]
      exact ENat.coe_le_coe.mpr (by omega : 1≤R)
    have hdist : G.dist b root = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab.symm
    exact tree_nbTail_zero G root R ht k root b hab (center_mem_graphBall G root R) hbBall
      (by simp [hdist]) (by omega)

theorem tree_root_return_exact (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (l : ℕ) (v : V) (ht : (graphBall G v l).IsTree) :
    (G.adjMatrix ℕ ^ l) v v = treeReturnCount d l := by
  rw [adj_pow_radial_expansion G d hd]
  exact eval_diagonal_eq G _ v (fun p hp hpos =>
    tree_nbMatrix_diagonal_zero G v l p.1 ht hpos (radialWord_height d l p hp))

/-- Exact finite trace comparison at all radii. The tree count is the
nonnegative radial/Dyck expansion constant coefficient. -/
theorem actual_return_trace_bound (G : SimpleGraph V) (d : ℕ) (hd : G.IsRegularOfDegree d)
    (l : ℕ) :
    Fintype.card V * treeReturnCount d l ≤ Matrix.trace (G.adjMatrix ℕ ^ l) ∧
    Matrix.trace (G.adjMatrix ℕ ^ l) ≤
      Fintype.card V * treeReturnCount d l +
        (Finset.univ.filter fun v : V => ¬(graphBall G v l).IsTree).card * d^l := by
  have hlo (v : V) : treeReturnCount d l ≤ (G.adjMatrix ℕ ^ l) v v := by
    rw [adj_pow_radial_expansion G d hd]
    exact eval_diagonal_lower G _ v
  have hup (v : V) : (G.adjMatrix ℕ ^ l) v v ≤ treeReturnCount d l +
      if ¬(graphBall G v l).IsTree then d^l else 0 := by
    by_cases ht : (graphBall G v l).IsTree
    · simp [ht,tree_root_return_exact G d hd l v ht]
    · simp only [ht,not_false_eq_true,if_true]
      have hsingle : (G.adjMatrix ℕ ^ l) v v ≤ ∑ w : V, (G.adjMatrix ℕ ^ l) v w :=
        Finset.single_le_sum (f := fun w => (G.adjMatrix ℕ ^ l) v w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      rw [adj_pow_row_sum G d hd] at hsingle
      omega
  constructor
  · simpa [Matrix.trace] using (Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hlo v))
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hup v)
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,
      ← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul] at h
    exact h

#print axioms backtrack_split
#print axioms nb_recurrence
#print axioms adj_pow_radial_expansion
#print axioms tree_nbMatrix_diagonal_zero
#print axioms actual_return_trace_bound

end Vu.DefectNBWalkTrace
