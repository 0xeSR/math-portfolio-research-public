import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace LedgerCircuit
open scoped BigOperators
noncomputable def logTwo (x:ℝ):ℝ:=Real.log x/Real.log 2

theorem logTwo_den_pos : 0<Real.log 2:=Real.log_pos (by norm_num)

theorem tag_purity_entropy_threshold (p:ℝ) (hp:0<p) (h:p≤1024/(112:ℝ)^2):
    7/2< -logTwo p :=by
  have hb: p^2<1/(2:ℝ)^7:=by
    have hsq:=mul_le_mul h h hp.le (by positivity :0≤(1024/(112:ℝ)^2))
    nlinarith only [hsq, show (1024/(112:ℝ)^2)^2<1/(2:ℝ)^7 by norm_num]
  have hl:=Real.log_lt_log (sq_pos_of_pos hp) hb
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow] at hl
  norm_num at hl
  unfold logTwo
  rw [←neg_div]
  apply (lt_div_iff₀ logTwo_den_pos).mpr
  linarith

theorem log_two_5_4_lt_third : logTwo (5/4)<1/3:=by
  have h:(5/4:ℝ)^3<2:=by norm_num
  have hl:=Real.log_lt_log (by positivity :0<(5/4:ℝ)^3) h
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold logTwo
  apply (div_lt_iff₀ logTwo_den_pos).mpr
  linarith

theorem log_two_seven_lower : (8/3:ℝ)<logTwo 7:=by
  have h:(2:ℝ)^8<7^3:=by norm_num
  have hl:=Real.log_lt_log (by positivity :0<(2:ℝ)^8) h
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  unfold logTwo
  apply (lt_div_iff₀ logTwo_den_pos).mpr
  linarith

theorem log_two_fiftysix_lower : (11/2:ℝ)<logTwo 56:=by
  have h:(2:ℝ)^11<56^2:=by norm_num
  have hl:=Real.log_lt_log (by positivity :0<(2:ℝ)^11) h
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  unfold logTwo
  apply (lt_div_iff₀ logTwo_den_pos).mpr
  linarith

theorem log_two_thirteen_upper : logTwo 13<4:=by
  have h:(13:ℝ)<2^4:=by norm_num
  have hl:=Real.log_lt_log (by norm_num :0<(13:ℝ)) h
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold logTwo
  apply (div_lt_iff₀ logTwo_den_pos).mpr
  linarith

theorem same_side_one_entropy_lower : 7/2<logTwo 7+6/7:=by
  linarith [log_two_seven_lower]
theorem same_side_two_entropy_lower : 7/2<logTwo 56-(13/28)*logTwo 13:=by
  linarith [log_two_fiftysix_lower,log_two_thirteen_upper]

theorem old_dual_bound (k:ℕ) (pay:ℝ)
    (hsmall:k≤80→pay≤5/2) (hlarge:81≤k→pay≤3):
    pay-(k:ℝ)/128≤5/2:=by
  by_cases h:k≤80
  · have :=hsmall h
    linarith [show (0:ℝ)≤k by positivity]
  · have hk:81≤k:=by omega
    have hc:(81:ℝ)≤k:=by exact_mod_cast hk
    linarith [hlarge hk]

theorem new_dual_gap (new old:ℝ) (hn:3-logTwo (5/4)≤new) (ho:old≤5/2):
    new-12/128-old>7/96:=by
  linarith [log_two_5_4_lt_third]

theorem concatenation_parameters : (5:ℕ)^4=625 ∧ (3:ℕ)^4=81 ∧ 3*5^4=1875 :=by decide

-- General finite scalar Rényi-2 lower bound for a normalized spectrum,
-- including zero eigenvalues (handled explicitly, not log of zero division).
theorem entropy_ge_minus_log_purity {I:Type*} [Fintype I] (p:I→ℝ)
    (hp:∀ i,0≤p i) (hn:∑ i,p i=1):
    -(∑ i,p i*Real.log (p i)) ≥ -Real.log (∑ i,(p i)^2):=by
  let Z:ℝ:=∑ i,(p i)^2
  have hex:∃ i,0<p i:=by
    by_contra h
    have hz:∀ i,p i=0:=by intro i;exact le_antisymm (le_of_not_gt (fun hi=>h ⟨i,hi⟩)) (hp i)
    simp [hz] at hn
  obtain ⟨i,hi⟩:=hex
  have hz:0<Z:=lt_of_lt_of_le (sq_pos_of_pos hi)
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>(p i)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i))
  have hpoint (j:I):p j*(Real.log (p j)-Real.log Z)≤(p j)^2/Z-p j:=by
    by_cases hj:p j=0
    · simp [hj]
    · have hjp:0<p j:=lt_of_le_of_ne (hp j) (Ne.symm hj)
      have h:=Real.log_le_sub_one_of_pos (div_pos hjp hz)
      rw [Real.log_div hj (ne_of_gt hz)] at h
      have hh:=mul_le_mul_of_nonneg_left h (hp j)
      have he:p j*(p j/Z-1)=(p j)^2/Z-p j:=by ring
      rwa [he] at hh
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint j)
  have he:∑ j,p j*(Real.log (p j)-Real.log Z)=
      (∑ j,p j*Real.log (p j))-Real.log Z:=by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hn,one_mul]
  rw [he,Finset.sum_sub_distrib,←Finset.sum_div,hn] at hs
  change (∑ j,p j*Real.log (p j))-Real.log Z≤Z/Z-1 at hs
  rw [div_self (ne_of_gt hz),sub_self] at hs
  change -(∑ i,p i*Real.log (p i))≥ -Real.log Z
  linarith

theorem tag_spectrum_entropy_lower {I:Type*} [Fintype I] (p:I→ℝ)
    (hp:∀ i,0≤p i) (hn:∑ i,p i=1)
    (hpur:(∑ i,(p i)^2)≤1024/(112:ℝ)^2):
    -(∑ i,p i*Real.log (p i))/Real.log 2>7/2:=by
  have hex:∃ i,0<p i:=by
    by_contra h
    have hz:∀ i,p i=0:=by intro i;exact le_antisymm (le_of_not_gt (fun hi=>h ⟨i,hi⟩)) (hp i)
    simp [hz] at hn
  obtain ⟨i,hi⟩:=hex
  have hv:0<∑ i,(p i)^2:=lt_of_lt_of_le (sq_pos_of_pos hi)
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>(p i)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i))
  have h1:=tag_purity_entropy_threshold _ hv hpur
  have h2:=entropy_ge_minus_log_purity p hp hn
  unfold logTwo at h1
  rw [←neg_div] at h1
  exact h1.trans_le (div_le_div_of_nonneg_right h2 logTwo_den_pos.le)

#print axioms entropy_ge_minus_log_purity
#print axioms tag_spectrum_entropy_lower
#print axioms logTwo_den_pos
#print axioms tag_purity_entropy_threshold
#print axioms log_two_5_4_lt_third
#print axioms log_two_seven_lower
#print axioms log_two_fiftysix_lower
#print axioms log_two_thirteen_upper
#print axioms same_side_one_entropy_lower
#print axioms same_side_two_entropy_lower
#print axioms old_dual_bound
#print axioms new_dual_gap
#print axioms concatenation_parameters
end LedgerCircuit
