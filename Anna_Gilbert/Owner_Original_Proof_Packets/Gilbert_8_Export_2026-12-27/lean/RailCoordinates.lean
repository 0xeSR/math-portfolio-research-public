import RailGraph
/-! Three real coordinates realize all prescribed repaired lengths.
The second coordinate makes both rungs tight and the third makes both
sides of each detour tight. -/
namespace Gilbert.RailCoordinates
open Finset Gilbert.RailGraph Gilbert.RailGraph.V
open Gilbert.Glue (PM)
noncomputable section

structure Pt where
  a : ℝ
  b : ℝ
  c : ℝ

def δ (p q : Pt) := max (max |p.a-q.a| |p.b-q.b|) |p.c-q.c|

lemma metric {α : Type} [Fintype α] (F : α → Pt) :
    PM univ (fun u v => δ (F u) (F v)) := by
  refine ⟨fun u _ => by simp [δ],fun u _ v _ => ?_,fun u _ v _ w _ => ?_⟩
  · simp only [δ]; rw [abs_sub_comm (F u).a,abs_sub_comm (F u).b,abs_sub_comm (F u).c]
  · simp only [δ,max_le_iff]
    refine ⟨⟨(abs_sub_le _ (F v).a _).trans ?_,(abs_sub_le _ (F v).b _).trans ?_⟩,
      (abs_sub_le _ (F v).c _).trans ?_⟩ <;> apply add_le_add <;> simp

lemma along {u v a b r : ℝ} (e : v-u = r) (l : |a-b| ≤ r) :
    δ ⟨u,a,0⟩ ⟨v,b,0⟩ = r := by
  have h := (abs_nonneg _).trans l
  simp only [δ,sub_self,abs_zero]
  rw [abs_sub_comm u,e,abs_of_nonneg h,max_eq_left l,max_eq_left h]

lemma across {u v a b r : ℝ} (e : a-b = r) (l : |u-v| ≤ r) :
    δ ⟨u,a,0⟩ ⟨v,b,0⟩ = r := by
  have h := (abs_nonneg _).trans l
  simp only [δ,sub_self,abs_zero]
  rw [e,abs_of_nonneg h,max_eq_right l,max_eq_left h]

lemma halves {u v a b r : ℝ} (x : |u-v| ≤ 2*r) (y : |a-b| ≤ 2*r) :
    δ ⟨u,a,0⟩ ⟨(u+v)/2,(a+b)/2,r⟩ = r ∧
    δ ⟨(u+v)/2,(a+b)/2,r⟩ ⟨v,b,0⟩ = r := by
  have h : 0 ≤ r := by linarith [abs_nonneg (u-v)]
  rw [abs_le] at x y
  simp only [δ,zero_sub,abs_neg,sub_zero,abs_of_nonneg h]
  constructor <;> apply max_eq_right <;> rw [max_le_iff] <;>
    constructor <;> rw [abs_le] <;> constructor <;> linarith

variable {n T : ℕ} {x : ℕ → ℕ} {f : ℕ → Bool}

def A (T : ℕ) (x : ℕ → ℕ) (f : ℕ → Bool) (b : Bool) (i : ℕ) :=
  (T:ℝ)+3+6*i+2*part x f b i
def B (T : ℕ) (b : Bool) := if b then (T:ℝ)+3 else -((T:ℝ)+3)
def C (T : ℕ) (f : ℕ → Bool) (b : Bool) (i : ℕ) :=
  let z := if f i = b then (T:ℝ)-1 else (T:ℝ)+1
  if b then z else -z
def L (x : ℕ → ℕ) (f : ℕ → Bool) (b : Bool) (i : ℕ) :=
  2+2*((if f i = b then x i else 0 : ℕ):ℝ)

def point (T : ℕ) (x : ℕ → ℕ) (f : ℕ → Bool) : V n → Pt
  | s => ⟨0,0,0⟩
  | t => ⟨W T n,0,0⟩
  | pre i b => ⟨A T x f b i,B T b,0⟩
  | post i b => ⟨A T x f b (i.val+1)-4,C T f b i,0⟩
  | mid i b => ⟨(A T x f b i+(A T x f b (i.val+1)-4))/2,
      (B T b+C T f b i)/2,(x i:ℝ)+1⟩

def length (T : ℕ) (x : ℕ → ℕ) (f : ℕ → Bool) (u v : V n) :=
  δ (point T x f u) (point T x f v)

lemma increment (i : ℕ) (b : Bool) :
    A T x f b (i+1)-4 - A T x f b i = L x f b i := by
  simp only [A,L,part,sum_range_succ,Nat.cast_add,Nat.cast_one]
  ring

lemma vertical (i : ℕ) (b : Bool) (h : 1 ≤ x i) :
    |B T b-C T f b i| ≤ L x f b i := by
  have w : (1:ℝ) ≤ x i := by exact_mod_cast h
  cases b <;> cases e : f i <;> simp [B,C,L,e,abs_le] <;> constructor <;> linarith

lemma triangle (i : Idx n) (b : Bool) (h : 1 ≤ x i) :
    length T x f (pre i b) (post i b) = L x f b i ∧
    length T x f (pre i b) (mid i b) = (x i:ℝ)+1 ∧
    length T x f (mid i b) (post i b) = (x i:ℝ)+1 := by
  have r := increment (T:=T) (x:=x) (f:=f) i b
  have j := vertical (T:=T) (f:=f) _ b h
  have m : L x f b i ≤ 2*((x i:ℝ)+1) := by
    unfold L; split <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) (x i)]
  have q : 0 ≤ L x f b i := (abs_nonneg _).trans j
  exact ⟨along r j,halves (by rw [abs_sub_comm,r,abs_of_nonneg q]; exact m) (j.trans m)⟩

lemma spread (h : ∀ b, part x f b (n+1) = T) {i : ℕ} (m : i ≤ n+1) :
    |A T x f true i - A T x f false i| ≤ 2*(T:ℝ) := by
  have bnd (b : Bool) : (part x f b i:ℝ) ≤ T := by
    exact_mod_cast (show part x f b i ≤ T by
      rw [← h b]; exact sum_le_sum_of_subset (range_mono m))
  unfold A
  rw [abs_le]
  constructor <;> linarith [bnd true,bnd false,Nat.cast_nonneg (α:=ℝ) (part x f true i),
    Nat.cast_nonneg (α:=ℝ) (part x f false i)]

end
end Gilbert.RailCoordinates
#print axioms Gilbert.RailCoordinates.triangle
