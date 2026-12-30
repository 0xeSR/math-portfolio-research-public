import SourceDispatcher
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace RankTwo
open Finset
noncomputable section

def es {ι : Type*} (s : Finset ι) (r : ι→ℝ) (j : ℕ) := ∑ t ∈ s.powersetCard j, ∏ i ∈ t, r i
theorem es1 {ι : Type*} (s : Finset ι) (r : ι→ℝ) : es s r 1 = ∑ i ∈ s, r i := by
  classical
  simp [es,Finset.powersetCard_one]
private theorem es_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι) (hx : x∉s)
    (r : ι→ℝ) (j : ℕ) : es (insert x s) r (j+1)=es s r (j+1)+r x*es s r j := by
  unfold es
  rw [powersetCard_succ_insert hx, sum_union]
  · congr 1
    rw [sum_image]
    · rw [mul_sum]; apply sum_congr rfl; intro t ht
      rw [prod_insert (fun h => hx ((mem_powersetCard.mp ht).1 h))]
    · intro a ha b hb he
      have hna : x∉a := fun h => hx ((mem_powersetCard.mp ha).1 h)
      have hnb : x∉b := fun h => hx ((mem_powersetCard.mp hb).1 h)
      simpa [hna,hnb] using congrArg (fun u : Finset ι => u.erase x) he
  · apply Finset.disjoint_left.mpr
    intro t ht hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact hx ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

theorem es2 {ι : Type*} (s : Finset ι) (r : ι→ℝ) :
     2*es s r 2 = (∑ i ∈ s,r i)^2 - ∑ i ∈ s, r i^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ι).powersetCard 2 = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [es,he]
  | @insert x s hx ih => rw [es_insert s x hx r 1,es1,sum_insert hx,sum_insert hx]; nlinarith only [ih]

theorem rooted_as_product (k : ℕ) (r : Fin (k+2)→ℝ) (z : ℝ) :
    fromCoeffs (k+2) (rooted r) z = ∏ i : Fin (k+2), (z-r i) := by
  let d := k+2
  have choose2 (n:ℕ) : (((n+2).choose 2:ℕ):ℝ)=C (n+2) := by
    induction n with
    | zero => norm_num [C]; rfl
    | succ n ih =>
      have h : (n+1+2).choose 2=(n+2).choose 1+(n+2).choose 2 := Nat.choose_succ_succ _ _
      rw [h,Nat.cast_add,Nat.choose_one_right,ih]; unfold C; push_cast; ring
  have hcoeff : ∀ j, j ≤ d → (d.choose j:ℝ)*rooted r j=es univ r j := by
    intro j hj
    rcases j with _|(_|(_|j))
    · simp [rooted,es]
    · rw [es1]; simp [rooted,d,Nat.choose_one_right]; field_simp
    · have e := es2 (univ : Finset (Fin (k+2))) r
      change (((k+2).choose 2:ℕ):ℝ)* ( ((∑ i,r i)^2-∑ i,r i^2)/((k+2:ℕ)*((k+2:ℕ)-1:ℝ)))=_
      rw [choose2]; push_cast; unfold C
      have hd : (k:ℝ)+2-1≠0 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      field_simp
      nlinarith only [e]
    · have hh : (d.choose (j+3):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
      change (d.choose (j+3):ℝ)*(es univ r (j+3)/(d.choose (j+3):ℝ)) = es univ r (j+3)
      field_simp
  unfold fromCoeffs
  rw [prod_sub (fun _ => z) r univ,Finset.sum_powerset]
  simp only [card_univ,Fintype.card_fin]
  apply sum_congr rfl
  intro j hj
  rw [mul_assoc ((-1:ℝ)^j) _ _,hcoeff j (by simpa [d] using Nat.le_of_lt_succ (mem_range.mp hj))]
  unfold es
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro u hu
  have hcard := (mem_powersetCard.mp hu).2
  simp [hcard,Finset.card_sdiff_of_subset (Finset.subset_univ u),mul_comm,mul_left_comm,mul_assoc]

/-- The rank-two positive constructor is backed by a genuine nonnegative real factorization. -/
theorem two_pos_roots {d : ℝ} (hd : 2≤d) {p : Q} (hm : 0≤p.1) (hb : 0≤p.2)
    (he : 4*C d*p.2 ≤ (d*p.1)^2) :
    ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ ∀ z, cut d p z=(z-a)*(z-b) := by
  let a := S d 1 p
  have hK : K d 1=d := by unfold K; ring
  have hL : L d 1=C d := by unfold L C; ring
  have hD : 0≤disc d 1 p := by unfold disc; rw [hK,hL]; linarith
  have hc : 0≤C d := by unfold C; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hdif : disc d 1 p ≤ (d*p.1)^2 := by unfold disc; rw [hK,hL]; nlinarith [mul_nonneg hc hb]
  have hi := Real.sqrt_le_sqrt hdif
  rw [Real.sqrt_sq (mul_nonneg (by linarith) hm)] at hi
  have ha := (top_root hD).1
  rw [hK,hL] at ha
  refine ⟨a,d*p.1-a,?_,?_,?_⟩
  · unfold a S; rw [hK]; positivity
  · unfold a S; rw [hK]; linarith
  · intro z; unfold a cut; nlinarith only [ha]

theorem mixed_signed_roots {d : ℝ} (hd : 2≤d) {p : Q} (hp : Mixed p) :
    ∃ a b : ℝ, 0<a ∧ b<0 ∧ ∀ z, cut d p z=(z-a)*(z-b) := by
  have hk : K d 1=d := by unfold K; ring
  have hl : L d 1=C d := by unfold L C; ring
  have hh := right_of hd (by norm_num : (0:ℝ)<1) hp
  rw [hk] at hh
  have hc : 0<C d := by unfold C; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hs : 0≤disc d 1 p := by
    unfold disc; rw [hk,hl]
    nlinarith [sq_nonneg (d*p.1),mul_neg_of_pos_of_neg hc hp.2.1]
  have he := (top_root hs).1
  rw [hk,hl] at he
  exact ⟨_,_,(mul_pos (by linarith : 0<d) hp.1).trans hh, sub_neg.mpr hh,
    fun z => by unfold cut; nlinarith only [he]⟩

#print axioms mixed_signed_roots
#print axioms rooted_as_product
#print axioms two_pos_roots
end
end RankTwo
