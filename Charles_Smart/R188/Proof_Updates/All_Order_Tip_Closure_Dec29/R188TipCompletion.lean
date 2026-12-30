import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace R188TipCompletion

abbrev V := ℝ × ℝ

def plus (a b : V) : V := (a.1+b.1,a.2+b.2)
def minus (a b : V) : V := (a.1-b.1,a.2-b.2)
def twice (a : V) : V := (2*a.1,2*a.2)
def negv (a : V) : V := (-a.1,-a.2)
def J (a : V) : V := (-a.2,a.1)

-- Doubled endpoint identities locating the F3 endpoint-parent tiles
-- in the actual rotated F1 copies inside the two periodic third tiles.
theorem endpoint_centers (v w z : V)
    (h1 : v.1+w.1+z.1=0) (h2 : v.2+w.2+z.2=0) :
    let h:=plus v (J (minus w z))
    minus (plus v (J v)) (twice (plus v w))=J h ∧
    minus (minus v (J v)) (twice (plus v z))=negv (J h) := by
  dsimp [plus,minus,twice,negv,J]
  constructor <;> apply Prod.ext <;> dsimp <;> linarith

-- Exact adjacent-star intersection in a triangular-leg basis.
-- This is the two-triangle quadrilateral with vertices
-- (0,0),(0,1),(1,0),(1,-1).
def Star (a b : ℝ) : Prop :=
  -1≤a ∧ a≤1 ∧ -1≤b ∧ b≤1 ∧ -1≤a+b ∧ a+b≤1

theorem star_intersection (a b : ℝ) :
    Star a b ∧ Star (a-1) b ↔
    0≤a ∧ a≤1 ∧ -1≤b ∧ b≤1 ∧ 0≤a+b ∧ a+b≤1 := by
  unfold Star
  constructor
  · intro h
    obtain ⟨a1,a2,b1,b2,c1,c2⟩ := h.1
    obtain ⟨d1,d2,e1,e2,f1,f2⟩ := h.2
    exact ⟨by linarith,a2,b1,b2,by linarith,c2⟩
  · rintro ⟨a1,a2,b1,b2,c1,c2⟩
    exact ⟨⟨by linarith,a2,b1,b2,by linarith,c2⟩,
      ⟨by linarith,by linarith,b1,b2,by linarith,by linarith⟩⟩

-- No two opposite third vertices across a triangular-grid edge are
-- neighbors. The edge (0,0) to (1,0) has opposite vertices (0,1),(1,-1).
theorem opposite_not_neighbor :
    ¬(((1:ℤ),(-2:ℤ))=(1,0) ∨ ((1:ℤ),(-2:ℤ))=(-1,0) ∨
       ((1:ℤ),(-2:ℤ))=(0,1) ∨ ((1:ℤ),(-2:ℤ))=(0,-1) ∨
       ((1:ℤ),(-2:ℤ))=(1,-1) ∨ ((1:ℤ),(-2:ℤ))=(-1,1)) := by
  decide

-- Inward ray: virtual tile shifted by v gives 2u-s>=1/2,
-- whereas a virtual tile shifted by w gives 2s-r>=1/2 and
-- the third shifted by v+w gives r+s>=1/2.
theorem cap_ray (u s r : ℝ) (hs:0≤s) (hcap:u+s<1/2)
    (hvirt:1/2≤2*u-s) (hr:0≤r) (hru:r≤u) :
    s<1/6 ∧ r+s<1/2 ∧ 2*s-r<1/2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem cap_start (r s : ℝ) (hr:r<1/4) (hs:0≤s) :
    2*r-s<1/2 := by linarith

-- Strictly inward side, and projection between chord endpoints.
theorem cap_projection (r s N c d : ℝ) (hr:r+s<1/2)
    (hs:0≤s) (hs6:s<1/6) (hN:0<N) (hc:0<c) (hNc:c≤N)
    (hd:d≤0) :
    (r-1/2)*N+s*d<0 ∧ -N/2<s*c ∧ s*c<N/2 := by
  have hh : r-1/2<0 := by linarith
  have hneg := mul_neg_of_neg_of_pos hh hN
  have hsd := mul_nonpos_of_nonneg_of_nonpos hs hd
  have hsc := mul_nonneg hs (le_of_lt hc)
  have hsc' : s*c < (1/6)*c := mul_lt_mul_of_pos_right hs6 hc
  constructor
  · linarith
  constructor <;> linarith

-- Positive projection of both successive grid steps onto the chord.
theorem step_projections (m n uu uv vv : ℝ)
    (hm:0<m) (hn:0<n) (huu:0<uu) (hvv:0<vv) (huv:0≤uv) :
    0<m*uu+n*uv ∧ 0<m*uv+n*vv := by
  constructor
  · exact add_pos_of_pos_of_nonneg (mul_pos hm huu) (mul_nonneg (le_of_lt hn) huv)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hm) huv) (mul_pos hn hvv)

-- Strict entry/exit inequalities exclude a diagonal-only contact
-- and force traversal of both triangular halves.
theorem crossed_diagonal (a b c d : ℝ)
    (hentry : (a=0 ∧ b<1) ∨ (b=0 ∧ a<1))
    (hexit : (c=1 ∧ 0<d) ∨ (d=1 ∧ 0<c)) :
    a+b<1 ∧ 1<c+d := by
  constructor
  · rcases hentry with ⟨ha,hb⟩|⟨hb,ha⟩ <;> linarith
  · rcases hexit with ⟨hc,hd⟩|⟨hd,hc⟩ <;> linarith

-- Selected projection intervals form a consecutive block.
theorem active_middle (L : ℕ → ℝ) (h : Monotone L) (w t : ℝ)
    (i j k : ℕ) (hij:i≤j) (hjk:j≤k)
    (hi : L i≤t ∧ t≤L i+w)
    (hk : L k≤t ∧ t≤L k+w) :
    L j≤t ∧ t≤L j+w := by
  exact ⟨le_trans (h hjk) hk.1,by linarith [h hij,hi.2]⟩

-- Exact projection overlap with the shared edge when stepping +U or +V.
theorem step_overlap (l a b t : ℝ) (ha:0≤a) (hb:0≤b) :
    ((l≤t ∧ t≤l+a+b) ∧ (l+a≤t ∧ t≤l+a+a+b) ↔ l+a≤t ∧ t≤l+a+b) ∧
    ((l≤t ∧ t≤l+a+b) ∧ (l+b≤t ∧ t≤l+b+a+b) ↔ l+b≤t ∧ t≤l+a+b) := by
  constructor <;> constructor <;> intro h
  · exact ⟨h.2.1,h.1.2⟩
  · exact ⟨⟨by linarith,h.2⟩,⟨h.1,by linarith⟩⟩
  · exact ⟨h.2.1,h.1.2⟩
  · exact ⟨⟨by linarith,h.2⟩,⟨h.1,by linarith⟩⟩

-- The finite ordered union argument underlying the perpendicular slices.
-- It remains valid for point intervals and arbitrary nonuniform widths.
def OrderConvex (S : ℝ → Prop) : Prop :=
  ∀ x y z, S x → S y → x≤z → z≤y → S z

theorem interval_order_convex (a b : ℝ) :
    OrderConvex (fun t=>a≤t ∧ t≤b) := by
  intro x y z hx hy h1 h2
  exact ⟨le_trans hx.1 h1,le_trans h2 hy.2⟩

theorem union_order_convex {A B : ℝ → Prop} (hA:OrderConvex A)
    (hB:OrderConvex B) (hAB:∃ t,A t ∧ B t) :
    OrderConvex (fun t=>A t ∨ B t) := by
  obtain ⟨t,htA,htB⟩ := hAB
  intro x y z hx hy hxz hzy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact Or.inl (hA x y z hx hy hxz hzy)
  · by_cases hz:z≤t
    · exact Or.inl (hA x t z hx htA hxz hz)
    · exact Or.inr (hB t y z htB hy (le_of_lt (lt_of_not_ge hz)) hzy)
  · by_cases hz:z≤t
    · exact Or.inr (hB x t z hx htB hxz hz)
    · exact Or.inl (hA t y z htA hy (le_of_lt (lt_of_not_ge hz)) hzy)
  · exact Or.inr (hB x y z hx hy hxz hzy)

def ChainUnion (A : ℕ → ℝ → Prop) (m : ℕ) (t : ℝ) : Prop :=
  ∃ i≤m, A i t

theorem chain_order_convex (A : ℕ → ℝ → Prop) (m : ℕ)
    (hA : ∀ i≤m, OrderConvex (A i))
    (hmeet : ∀ i<m, ∃ t,A i t ∧ A (i+1) t) :
    OrderConvex (ChainUnion A m) := by
  induction m with
  | zero =>
    have hi : ChainUnion A 0=A 0 := by
      funext t; apply propext
      constructor
      · rintro ⟨i,hi,h⟩
        have e : i=0 := Nat.eq_zero_of_le_zero hi
        simpa [e] using h
      · intro h; exact ⟨0,Nat.le_refl 0,h⟩
    rw [hi]
    exact hA 0 (Nat.le_refl 0)
  | succ m ih =>
    have hOld := ih (fun i hi=>hA i (Nat.le_succ_of_le hi))
      (fun i hi=>hmeet i (Nat.lt_succ_of_lt hi))
    have hNext := hA (m+1) (Nat.le_refl _)
    have hm : ∃ t, ChainUnion A m t ∧ A (m+1) t := by
      obtain ⟨t,ht1,ht2⟩ := hmeet m (Nat.lt_succ_self m)
      exact ⟨t,⟨m,Nat.le_refl m,ht1⟩,ht2⟩
    have he : ChainUnion A (m+1)=(fun t=>ChainUnion A m t ∨ A (m+1) t) := by
      funext t; apply propext
      constructor
      · rintro ⟨i,hi,ht⟩
        by_cases h:i≤m
        · exact Or.inl ⟨i,h,ht⟩
        · have e:i=m+1 := by omega
          exact Or.inr (by simpa [e] using ht)
      · rintro (⟨i,hi,ht⟩|ht)
        · exact ⟨i,Nat.le_succ_of_le hi,ht⟩
        · exact ⟨m+1,Nat.le_refl _,ht⟩
    rw [he]
    exact union_order_convex hOld hNext hm

end R188TipCompletion
#print axioms R188TipCompletion.endpoint_centers
#print axioms R188TipCompletion.star_intersection
#print axioms R188TipCompletion.opposite_not_neighbor
#print axioms R188TipCompletion.cap_ray
#print axioms R188TipCompletion.cap_start
#print axioms R188TipCompletion.cap_projection
#print axioms R188TipCompletion.step_projections
#print axioms R188TipCompletion.crossed_diagonal
#print axioms R188TipCompletion.active_middle
#print axioms R188TipCompletion.step_overlap
#print axioms R188TipCompletion.interval_order_convex
#print axioms R188TipCompletion.union_order_convex
#print axioms R188TipCompletion.chain_order_convex
