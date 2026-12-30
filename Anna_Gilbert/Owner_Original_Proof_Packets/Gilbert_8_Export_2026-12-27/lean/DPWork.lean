import CompactRows
import IntegerDP

/-! Counts for actual list tables in the executable evaluator. -/
namespace Gilbert.DPWork
open Gilbert.CompactRows Gilbert.IntegerBands Gilbert.IntegerDP
open Gilbert.TaggedNet Gilbert.IntervalProgram Gilbert.WidthProgram Finset

variable {V : Type*} [DecidableEq V]

lemma flat_limit {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (h : ∀ i ∈ L, (f i).length ≤ k) : (L.flatMap f).length ≤ L.length*k := by
  induction L with
  | nil => simp
  | cons i t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul,add_comm _ k]
    exact Nat.add_le_add (h i (by simp)) (ih (fun j m => h j (by simp [m])))

def putCalls (i : Bin) : Row → ℕ
  | [] => 0
  | j::t => 1 + if cross i j then putCalls (unionBin i j) t else putCalls i t

def tests : Row → ℕ
  | [] => 0
  | i::t => tests t + if valid i then putCalls i (tidy t) else 0

lemma put_bound (i : Bin) (L : Row) :
    putCalls i L ≤ L.length ∧ (put i L).length ≤ L.length+1 := by
  induction L generalizing i with
  | nil => simp [put,putCalls]
  | cons j t ih =>
    have a := ih i
    have b := ih (unionBin i j)
    simp only [putCalls,put,List.length_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

lemma test_bound (L : Row) : tests L ≤ L.length^2 ∧ (tidy L).length ≤ L.length := by
  induction L with
  | nil => simp [tidy,tests]
  | cons i t ih =>
    have a := put_bound i (tidy t)
    simp only [tests,tidy,List.length_cons]
    split <;> constructor <;> nlinarith

def Small (p : Table) (M R : ℕ) := ∀ c < M, (read p c).length ≤ R

lemma raw_bound {M R c : ℕ} {p q : Table} (op : Bin → Bin → Bin) (l : c < M)
    (a : Small p M R) (b : Small q M R) : (raw op p q c).length ≤ M*(R*R) := by
  unfold raw
  refine le_trans (flat_limit _ _ (R*R) ?_) (by rw [List.length_range]; exact Nat.mul_le_mul_right _ l)
  intro i h
  have := List.mem_range.mp h
  refine le_trans (flat_limit _ _ R ?_) (Nat.mul_le_mul_right _ (a i (by omega)))
  intro x _
  rw [List.length_map]
  exact b _ (by omega)

lemma bounded (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (hw : ∀ e ∈ D, 1 ≤ w e)
    (io : Bool) (t : TaggedNet.Tree V) {M R : ℕ}
    (r : Records M io (view D w t) ≤ R) : Small (tab D w io M t) M R := by
  intro c h
  obtain ⟨s,y⟩ := implements D w hw io M t c h
  obtain ⟨a,b⟩ := ready io (view D w t) c
  rw [length_eq _ s a b y]
  exact le_trans (single_le_sum (f:=fun i => (eval io (view D w t) i).card)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr h)) r

def rowsCost (M : ℕ) (op : Bin → Bin → Bin) (p q : Table) : ℕ :=
  ∑ c ∈ range M, ((raw op p q c).length + tests (raw op p q c))

def cap (M R : ℕ) := M * (M*(R*R) + (M*(R*R))^2)

lemma layer_cost {M R : ℕ} {p q : Table} (op : Bin → Bin → Bin)
    (a : Small p M R) (b : Small q M R) : rowsCost M op p q ≤ cap M R := by
  unfold rowsCost cap
  calc
    _ ≤ ∑ _c ∈ range M, (M*(R*R)+(M*(R*R))^2) := by
      apply sum_le_sum
      intro c h
      have v := raw_bound op (mem_range.mp h) a b
      exact Nat.add_le_add v ((test_bound _).1.trans (Nat.pow_le_pow_left v _))
    _ = _ := by simp

def cost (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool) (M : ℕ) : TaggedNet.Tree V → ℕ
  | .tip _ _ => M
  | .par p q => cost D w io M p + cost D w io M q +
      rowsCost M both (tab D w io M p) (tab D w io M q)
  | .ser p q => cost D w io M p + cost D w io M q +
      rowsCost M joinBin (tab D w io M p) (tab D w io M q)

lemma here {f : Plan → Prop} {p : Plan} (h : Every f p) : f p := by
  cases p <;> first | exact h | exact h.1

theorem total (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (hw : ∀ e ∈ D, 1 ≤ w e)
    (io : Bool) (t : TaggedNet.Tree V) (M R : ℕ)
    (bound : Every (fun p => Records M io p ≤ R) (view D w t)) :
    cost D w io M t + cap M R ≤ leaves t * (M + cap M R) := by
  induction t with
  | tip a b => simp [leaves,cost]
  | par p q l r =>
    rw [view,Every] at bound
    obtain ⟨_,a,b⟩ := bound
    have k := layer_cost both (bounded D w hw io p (here a)) (bounded D w hw io q (here b))
    rw [cost,leaves,add_mul]
    have := l a; have := r b; omega
  | ser p q l r =>
    rw [view,Every] at bound
    obtain ⟨_,a,b⟩ := bound
    have k := layer_cost joinBin (bounded D w hw io p (here a)) (bounded D w hw io q (here b))
    rw [cost,leaves,add_mul]
    have := l a; have := r b; omega

end Gilbert.DPWork
#print axioms Gilbert.DPWork.total
