import RankTwoCoefficients
import Mathlib.Algebra.Order.Chebyshev
namespace RankTwo
open Finset
noncomputable section
abbrev A := ℕ → ℝ
def prodA (a b : A) : A := fun j => a j*b j
/-- Normalized elementary coefficients of the monic polynomial with the given roots.
The first two are expressed via Newton's identities. -/
def rooted {d : ℕ} (r : Fin d → ℝ) : A
  | 0 => 1
  | 1 => (∑ i, r i)/d
  | 2 => ((∑ i, r i)^2-∑ i,r i^2)/((d:ℝ)*((d:ℝ)-1))
  | j+3 => (∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard (j+3), ∏ i ∈ s, r i)/(d.choose (j+3) : ℝ)

/-- Nonnegative-rooted polynomials. The rank-two constructor is the explicit
quadratic formula (nonnegative sum, nonnegative product, nonnegative discriminant). -/
inductive Pos (k : ℕ) : A → Prop
  | roots (r : Fin (k+2) → ℝ) (hr : ∀ i, 0 ≤ r i) : Pos k (rooted r)
  | two (p : Q) (hm : 0≤p.1) (hb : 0≤p.2)
      (hd : 4*C (k+2)*p.2 ≤ (((k:ℝ)+2)*p.1)^2) : Pos k (coeff p)

def Common (k : ℕ) (a : A) := Pos k a ∨ ∃ p, Mixed p ∧ a=coeff p

theorem newton {k : ℕ} {a : A} (h : Pos k a) :
    a 0=1 ∧ 0≤a 1 ∧ 0≤a 2 ∧ a 2≤(a 1)^2 := by
  cases h with
  | roots r hr =>
    let d : ℝ := k+2
    have hd : 2≤d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hp : 0<d*(d-1) := mul_pos (by linarith) (by linarith)
    have s := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (fun i _ => hr i)
    have cs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=r)
    simp only [card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at cs
    refine ⟨rfl, by change 0≤ (∑ i, r i) / (k+2:ℕ); exact div_nonneg (Finset.sum_nonneg (fun i _ => hr i)) (by positivity), ?_, ?_⟩
    · change 0 ≤ ((∑ i,r i)^2-∑ i,r i^2)/_
      exact div_nonneg (sub_nonneg.mpr s) (by simpa [d] using hp.le)
    · change ((∑ i,r i)^2-∑ i,r i^2)/_ ≤ ((∑ i,r i)/_)^2
      push_cast
      change ((∑ i,r i)^2-∑ i,r i^2)/(d*(d-1)) ≤ ((∑ i,r i)/d)^2
      have hdpos : 0<d := by linarith
      rw [div_pow]
      apply (div_le_div_iff₀ hp (sq_pos_of_pos hdpos)).mpr
      change (∑ i,r i)^2 ≤ d * ∑ i,r i^2 at cs
      nlinarith only [mul_le_mul_of_nonneg_left cs hdpos.le]
  | two p hm hb hd =>
    refine ⟨rfl,hm,hb,?_⟩
    change p.2≤p.1^2
    let d : ℝ := k+2
    have hd0 : 2≤d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) k]
    change 4*C d*p.2 ≤ (d*p.1)^2 at hd
    unfold C at hd
    by_contra! bad
    have h := mul_pos (sq_pos_of_pos (by linarith : 0<d)) (sub_pos.mpr bad)
    have j := mul_nonneg (mul_nonneg (by linarith : 0≤d) (by linarith : 0≤d-2)) hb
    nlinarith only [h,j,hd]

theorem strict_larger (k : ℕ) : ∃ a, Common k a ∧ ¬ Pos k a := by
  let p : Q := (1,-1/4)
  have h : Mixed p := by norm_num [Mixed,p]
  refine ⟨coeff p,Or.inr ⟨p,h,rfl⟩,?_⟩
  intro hc; have hh := (newton hc).2.2.1
  norm_num [p,coeff] at hh

theorem mixed_with_positive {k : ℕ} {p : Q} {a : A} (hp : Mixed p) (ha : Pos k a) :
    Common k (prodA (coeff p) a) := by
  obtain ⟨ha0,h1,h2,hb⟩ := newton ha
  have eq : prodA (coeff p) a = coeff (p.1*a 1,p.2*a 2) := by
    funext j; rcases j with _|(_|(_|j)) <;> simp [prodA,coeff,ha0]
  rw [eq]
  rcases h2.eq_or_lt with hz|hz
  · apply Or.inl
    apply Pos.two _ (mul_nonneg hp.1.le h1)
    · simp [←hz]
    · simpa [←hz] using sq_nonneg (((k:ℝ)+2)*(p.1*a 1))
  · have hn : 0<a 1 := by by_contra! hh; have := le_antisymm hh h1; simp [this] at hb; linarith
    exact Or.inr ⟨_,mixed_closed hp hn hz hb,rfl⟩

theorem two_mixed_positive {k : ℕ} {p q : Q} (hp : Mixed p) (hq : Mixed q) :
    Pos k (prodA (coeff p) (coeff q)) := by
  have eq : prodA (coeff p) (coeff q)=coeff (conv p q) := funext (fun j => (def14 p q j).symm)
  rw [eq]
  have hh := (both (d:=(k:ℝ)+2) (t:=1) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) hp hq).1
  have hK : K ((k:ℝ)+2) 1 = k+2 := by unfold K; ring
  have hL : L ((k:ℝ)+2) 1 = C (k+2) := by unfold L C; ring
  simp only [disc,hK,hL] at hh
  exact Pos.two _ (mul_nonneg hp.1.le hq.1.le) (mul_nonneg_of_nonpos_of_nonpos hp.2.1.le hq.2.1.le) (by linarith)

/-- Exact all-pairs closure, with classical published positive-positive closure
isolated as an explicit input rather than smuggled in as an axiom. -/
theorem common_closed {k : ℕ}
    (base : ∀ a b, Pos k a → Pos k b → Pos k (prodA a b))
    {a b : A} (ha : Common k a) (hb : Common k b) : Common k (prodA a b) := by
  rcases ha with ha|⟨p,hp,rfl⟩ <;> rcases hb with hb|⟨q,hq,rfl⟩
  · exact Or.inl (base _ _ ha hb)
  · have h := mixed_with_positive hq ha
    exact (show prodA (coeff q) a = prodA a (coeff q) from funext (fun j => mul_comm _ _)) ▸ h
  · exact mixed_with_positive hp hb
  · exact Or.inl (two_mixed_positive hp hq)

end
end RankTwo
