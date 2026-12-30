import JointExtremum

/-! One fixed dictionary works simultaneously for every suffix with
the same layer data. It need not encode an arbitrary set of real profiles. -/
namespace Gilbert.JointWord
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.JointRun Gilbert.JointThreshold
open Gilbert.JointExtremum Gilbert.OffsetCount
variable {I L : Type*} {v : I → ℝ}

def Named (v : I → ℝ) (x : ℝ) := ∃ i, v i = x

lemma two (z : Named v 0) {x y : ℝ} (a : Named v x) (b : Named v y) :
    ∃ u, value v u = x+y := by
  obtain ⟨k,hk⟩ := z
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨fun m => if m = 0 then i else if m = 1 then j else k,?_⟩
  have e (m : Fin 50) :
      v (if m = 0 then i else if m = 1 then j else k) =
      (if m = 0 then x else 0)+(if m = 1 then y else 0) := by
    split_ifs <;> simp_all
  simp only [value,e,Finset.sum_add_distrib]
  simp

lemma word {n : ℕ} {a : ℕ → Action} {w h : ℝ} {S : ℕ → ℝ}
    (z : Named v 0) (c : Named v w)
    (s : ∀ t, t < n → Named v (S t))
    (b : ∀ t, t < n → ∀ i u, a t = .upper i u → Named v u)
    (m : Available a n w S h) : ∃ u, value v u = h := by
  rcases m with e|⟨t,l,i,u,f,g⟩
  · rw [e]; simpa using two z c z
  · rw [g]; exact two z (b t l i u f) (s t l)

structure Data where
  order : Order3
  w : ℝ
  layer : Finset State

def pool (d : L → Data) (v : I → ℝ) (k : L × Bool) (h x : Word I) : Set ℝ :=
  let a := d k.1
  if k.2 then {y | options a.order a.w (value v h) a.layer y (value v x)}
  else {y | options a.order a.w (value v h) a.layer (value v x) y}

/-- Labels determine the table at the first switch, port order and cap.
The same function encodes all extremal offsets, for both signs. -/
theorem centers (d : L → Data) (z : Named v 0) :
    ∃ f : L × Bool → Word I → Word I → ℝ,
    ∀ (l : L) (n : ℕ) (K A B H : ℝ) (p : ℕ → State) (a : ℕ → Action)
      (T : ℕ → Finset State) (S : ℕ → ℝ),
      History n (d l).order K A B (d l).w H p a T →
      T 0 = (d l).layer →
      (∀ t, t < n → intact a t → S t = motion a (d l).order.z t) →
      Named v (d l).w → (∀ t, t < n → Named v (S t)) →
      (∀ t, t < n → ∀ i u, a t = .upper i u → Named v u) →
      ((∃ x, value v x = A) ∨ (∃ x, value v x = B)) →
      ∀ sign : Bool, ∃ c, center v f c = if sign then A+B else -(A+B) := by
  obtain ⟨f,k⟩ := best_function (pool d v) Prod.snd
  refine ⟨f,?_⟩
  intro l n K A B H p a T S r m g cw s b simple sign
  obtain ⟨h,y,_,_,ma,mi⟩ := lemma_two r S g
  obtain ⟨u,hu⟩ := word z cw s b y
  rw [m] at ma mi
  rcases simple with ⟨x,hx⟩|⟨x,hx⟩
  · have h1 : f (l,false) u x = B := k (l,false) u x B (by
      simpa [pool,hu,hx] using mi)
    exact ⟨.inr (sign,(l,false),u,x),by simp [center,hx,h1]⟩
  · have h1 : f (l,true) u x = A := k (l,true) u x A (by
      simpa [pool,hu,hx] using ma)
    exact ⟨.inr (sign,(l,true),u,x),by simp [center,hx,h1,add_comm]⟩

end Gilbert.JointWord
#print axioms Gilbert.JointWord.centers
