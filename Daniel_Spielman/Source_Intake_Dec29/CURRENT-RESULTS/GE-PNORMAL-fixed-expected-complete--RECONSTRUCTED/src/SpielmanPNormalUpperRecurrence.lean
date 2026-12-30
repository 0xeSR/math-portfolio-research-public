import SpielmanPNormalUpperAlgebra
open Finset
open scoped NNReal
namespace PNormalUpper
noncomputable section
variable {I J:Type*} [DecidableEq I] [DecidableEq J]

/-- Exact finite pivot-choice tree. Every pivot row is drawn with normalized
p-energy weight; active rows and columns are erased; actual Schur complement
and its multipliers and saved pivot row are recorded. Zero-weight branches
contribute zero, even if a zero pivot was hypothetically evaluated. -/
def expected (p:ℝ)(F:ℝ≥0→ℝ≥0→ℝ≥0) :
    List J → (I→J→ℝ) → Finset I → Finset J → ℝ≥0 → ℝ≥0 → ℝ≥0
  | [],_,_,_,l,u => F l u
  | j::js,A,R,C,l,u =>
    ∑ i∈R,weight p A R j i *
      expected p F js (schur A i j) (R.erase i) (C.erase j)
      (l+multEnergy p A R i j) (u+rowEnergy p A i C)

lemma q_ge_one {p:ℝ}(hp:1≤p): (1:ℝ≥0)≤(2:ℝ≥0)^p := by
  exact NNReal.one_le_rpow (by norm_num) (by linarith)

theorem expected_energy_bound (p:ℝ)(hp:1≤p)(F:ℝ≥0→ℝ≥0→ℝ≥0)(d:ℝ≥0)
    (hF:∀ l u,F l u≤d+l+u) (js:List J)(A:I→J→ℝ)(R:Finset I)(C:Finset J)(l u:ℝ≥0):
    expected p F js A R C l u ≤ d+l+u+(js.length:ℝ≥0)*R.card+
      (js.length:ℝ≥0)*((2:ℝ≥0)^p)^js.length*energy p A R C := by
  induction js generalizing A R C l u with
  | nil => simpa [expected] using hF l u
  | cons j js ih =>
    let q:ℝ≥0 := (2:ℝ≥0)^p
    let t:ℝ≥0 := js.length
    let E:=energy p A R C
    let D:=d+l+u+t*R.card
    let K:=t*q^js.length
    let w:=weight p A R j
    let S:=fun i=>energy p (schur A i j) (R.erase i) (C.erase j)
    let m:=fun i=>multEnergy p A R i j
    let r:=fun i=>rowEnergy p A i C
    have hq:1≤q:=q_ge_one hp
    have hb:1≤q^(js.length+1):=one_le_pow₀ hq
    change (∑ i∈R,w i*expected p F js (schur A i j) (R.erase i) (C.erase j)
        (l+m i) (u+r i)) ≤ _
    calc
      _≤ ∑ i∈R,w i*(D+m i+r i+K*S i) := by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_left'
        apply (ih _ _ _ _ _).trans
        have hc : ((R.erase i).card:ℝ≥0)≤R.card:=by exact_mod_cast card_le_card (erase_subset i R)
        have hh:t*((R.erase i).card:ℝ≥0)≤t*R.card:=mul_le_mul_left' hc _
        change d+(l+m i)+(u+r i)+t*((R.erase i).card:ℝ≥0)+K*S i ≤ _
        calc
          _≤d+(l+m i)+(u+r i)+t*R.card+K*S i:=add_le_add (add_le_add le_rfl hh) le_rfl
          _=_:=by dsimp [D];ring
      _= (∑ i∈R,w i)*D+(∑ i∈R,w i*m i)+(∑ i∈R,w i*r i)+
           K*(∑ i∈R,w i*S i):=by
        simp_rw [mul_add,Finset.sum_add_distrib]
        rw [←Finset.sum_mul]
        congr 1
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _≤ D+R.card+E+K*(q*E):=by
        have hw: (∑ i∈R,w i)≤1:=sum_weight_le p A R j
        have hm: (∑ i∈R,w i*m i)≤R.card:=weighted_multiplier_energy p (by linarith) A R j
        have hr: (∑ i∈R,w i*r i)≤E:=weighted_row_energy p A R C j
        have hS: (∑ i∈R,w i*S i)≤q*E:=weighted_schur_energy p hp A R C j
        have hD:(∑ i∈R,w i)*D≤D:=mul_le_of_le_one_left' hw
        exact add_le_add (add_le_add (add_le_add hD hm) hr) (mul_le_mul_left' hS _)
      _≤D+R.card+q^(js.length+1)*E+K*(q*E):=by
        have hh:E≤q^(js.length+1)*E:=le_mul_of_one_le_left' hb
        exact add_le_add (add_le_add le_rfl hh) le_rfl
      _=_:=by
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        dsimp [D,K,E,t,q]
        rw [pow_succ]
        ring

#print axioms expected_energy_bound
end
end PNormalUpper
