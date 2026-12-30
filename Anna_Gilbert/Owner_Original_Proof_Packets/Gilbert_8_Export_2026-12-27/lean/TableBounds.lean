import DPWork
import TaggedProof
import GreedyWidth

/-! Bounds on the actual bottom-up integer tables, for every budget.
All coordinates are bounded by the number of leaves times the largest
weight, even at parallel nodes and on rays. -/
namespace Gilbert.TableBounds
open Gilbert.IntegerDP Gilbert.IntegerBands Gilbert.TaggedNet
open Gilbert.EndpointSize Gilbert.IntervalProgram Gilbert.WidthProgram
open Gilbert.GreedyWidth Gilbert.BagDecision Gilbert.DPWork Finset SimpleGraph

def Limited (B : ℕ) (L : Row) := ∀ i ∈ L, EndpointSize.Small B (band i)

lemma put_limited {B : ℕ} {i : Bin} {L : Row} (a : EndpointSize.Small B (band i))
    (b : Limited B L) : Limited B (put i L) := by
  induction L generalizing i with
  | nil => simpa [Limited,put]
  | cons j t ih =>
    have jh := b j (by simp)
    have th : Limited B t := fun k m => b k (by simp [m])
    rw [put]
    split
    · apply ih _ th
      rw [union_spec]
      exact ⟨min_size a.1 jh.1,max_size a.2 jh.2⟩
    · intro k m
      rcases List.mem_cons.mp m with rfl|m
      · exact jh
      · exact ih a th k m

lemma tidy_limited {B : ℕ} {L : Row} (v : Limited B L) : Limited B (tidy L) := by
  induction L with
  | nil => simp [tidy,Limited]
  | cons i t ih =>
    have a := ih (fun k m => v k (by simp [m]))
    rw [tidy]; split
    · exact put_limited (v i (by simp)) a
    · exact a

lemma combine_limit {M B C : ℕ} {p q : Table} (op : Bin → Bin → Bin)
    (h : ∀ i j, EndpointSize.Small B (band i) → EndpointSize.Small C (band j) →
      EndpointSize.Small (B+C) (band (op i j)))
    (a : ∀ c < M, Limited B (read p c)) (b : ∀ c < M, Limited C (read q c)) :
    ∀ c < M, Limited (B+C) (read (make op M p q) c) := by
  intro c l
  unfold make
  rw [lookup l]
  apply tidy_limited
  intro i hi
  simp only [raw,List.mem_flatMap,List.mem_range,List.mem_map] at hi
  obtain ⟨t,lt,x,m,y,n,rfl⟩ := hi
  exact h x y (a t (by omega) x m) (b (c-t) (by omega) y n)

lemma leaf_limit (io : Bool) (w c : ℕ) {B : ℕ} (l : w ≤ B) :
    EndpointSize.Small B (band (leafBin io w c)) := by
  have a := mono (EndpointSize.nat w) l
  unfold leafBin
  split_ifs <;> simp only [band,EndpointSize.Small,Int.cast_natCast,Int.cast_zero] <;>
    constructor <;> first | exact a | exact EndpointSize.zero _

variable {V : Type*} [DecidableEq V]

theorem endpoints (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) {B : ℕ}
    (hi : ∀ e ∈ D, w e ≤ B) (io : Bool) (M : ℕ) (t : TaggedNet.Tree V) :
    ∀ c < M, Limited (leaves t * B) (read (tab D w io M t) c) := by
  induction t with
  | tip a b =>
    intro c l
    simp only [leaves,one_mul,tab,lookup l]
    intro i m
    obtain rfl := List.mem_singleton.mp m
    apply leaf_limit; split
    · exact hi _ (by assumption)
    · omega
  | par p q a b =>
    rw [tab,leaves,add_mul]
    exact combine_limit _ (fun i j x y => by rw [both_spec]; exact EndpointSize.parallel x y) a b
  | ser p q a b =>
    rw [tab,leaves,add_mul]
    exact combine_limit _ (fun i j x y => by rw [join_spec]; exact EndpointSize.series x y) a b

theorem bounds {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (tw : WidthAtMostTwo G) (size : 2 ≤ Fintype.card V) (w : Sym2 V → ℕ)
    (pos : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (io : Bool) :
    let n := 2*(Fintype.card V-2)+1
    let M := G.edgeFinset.card+1
    ∃ p, compile (Fintype.card V-2) univ G.edgeFinset = some p ∧
      leaves p = n ∧ cost G.edgeFinset w io M p ≤ n*(M+cap M (n*M)) ∧
      ∀ B, (∀ e ∈ G.edgeFinset, w e ≤ B) →
        ∀ c < M, Limited (n*B) (read (tab G.edgeFinset w io M p) c) := by
  let M := G.edgeFinset.card+1
  obtain ⟨p,u,v,h,t,_,sz⟩ := compiled (Fintype.card V-2) univ G.edgeFinset tw
    (by rw [card_univ]; omega)
  obtain ⟨_,_,_,_,b⟩ := TaggedProof.realizes t G.edgeFinset w
  have z := total _ w pos io p M _ (b M io (leaves p) le_rfl)
  rw [sz] at z
  refine ⟨p,h,sz,(Nat.le_add_right _ _).trans z,?_⟩
  intro B hi
  have k := endpoints _ w hi io M p
  rw [sz] at k
  exact k

end Gilbert.TableBounds
#print axioms Gilbert.TableBounds.bounds
