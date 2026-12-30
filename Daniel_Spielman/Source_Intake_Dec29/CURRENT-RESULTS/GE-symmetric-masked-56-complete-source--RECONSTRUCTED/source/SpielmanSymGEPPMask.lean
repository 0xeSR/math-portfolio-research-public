import SpielmanSymGEPPTrace
import SpielmanBiconicGaussianNorm
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory Set SmoothedGaussian BiconicSmoothed Finset
open scoped ENNReal NNReal
namespace SymGEPPRecovery
noncomputable section

def baseB {n:ℕ}(i j:Side n):ℝ :=
  if j.val=n then 1 else if i=j then 2 else if j.val < i.val then -1 else 0

def base {n:ℕ}:Mat n
  | .inr i,.inl j=>baseB i j
  | .inl j,.inr i=>baseB i j
  | _,_=>0

abbrev NoiseIdx (n:ℕ):=(Side n×Side n)⊕Ix n
abbrev Noise (n:ℕ):=E (NoiseIdx n)

def crossNoise {n:ℕ}(g:Noise n)(i j:Side n):ℝ :=
  if baseB i j=0 then 0 else g (Sum.inl (i,j))

def maskNoise {n:ℕ}(g:Noise n):Mat n
  | .inr i,.inl j=>crossNoise g i j
  | .inl j,.inr i=>crossNoise g i j
  | .inl i,.inl j=>if i=j then g (Sum.inr (Sum.inl i)) else 0
  | .inr i,.inr j=>if i=j then g (Sum.inr (Sum.inr i)) else 0

def η (n:ℕ):ℝ:=1/(16*(n+1:ℝ))
def scale (n:ℕ):ℝ:=1/(4*(n+1:ℝ))
def σ (n:ℕ):ℝ:=scale n*η n
def raw {n:ℕ}(g:Noise n):Mat n := fun i j=>base i j+η n*maskNoise g i j
def normalized {n:ℕ}(g:Noise n):Mat n:=fun i j=>scale n*raw g i j

theorem base_symm {n:ℕ}(i j:Ix n):base i j=base j i := by cases i <;> cases j <;> rfl
theorem mask_symm {n:ℕ}(g:Noise n)(i j:Ix n):maskNoise g i j=maskNoise g j i := by
  cases i <;> cases j <;> simp [maskNoise,eq_comm] <;> split_ifs <;> simp_all
theorem normalized_symm {n:ℕ}(g:Noise n)(i j:Ix n):normalized g i j=normalized g j i := by
  simp only [normalized,raw,base_symm i j,mask_symm g i j]

theorem normalized_model {n:ℕ}(g:Noise n)(i j:Ix n):
    normalized g i j=scale n*base i j+σ n*maskNoise g i j:=by unfold normalized raw σ;ring

lemma noise_bound {n:ℕ}(g:Noise n)(hg:‖g‖ ≤ 4*(n+1:ℝ))(i j:Ix n):
    |maskNoise g i j| ≤ 4*(n+1:ℝ) := by
  have hcoord (u:NoiseIdx n): |g u| ≤ 4*(n+1:ℝ) := (PiLp.norm_apply_le g u).trans hg
  cases i <;> cases j <;> simp only [maskNoise,crossNoise] <;> split_ifs <;> first
    | exact hcoord _
    | simp; positivity

lemma scaled_noise_bound {n:ℕ}(g:Noise n)(hg:‖g‖ ≤ 4*(n+1:ℝ))(i j:Ix n):
    |η n*maskNoise g i j| ≤ 1/4 := by
  rw [abs_mul,abs_of_pos (by unfold η;positivity)]
  calc
    _ ≤ η n*(4*(n+1:ℝ)):=mul_le_mul_of_nonneg_left (noise_bound g hg i j) (by unfold η;positivity)
    _=_:=by unfold η; field_simp; ring

lemma baseB_abs {n:ℕ}(i j:Side n):|baseB i j| ≤ 2 := by
  unfold baseB;split_ifs <;> norm_num
lemma base_abs {n:ℕ}(i j:Ix n):|base i j| ≤ 2 := by
  cases i <;> cases j <;> simp [base,baseB_abs]
theorem raw_entry_bound {n:ℕ}(g:Noise n)(hg:‖g‖ ≤ 4*(n+1:ℝ))(i j:Ix n):
    |raw g i j| ≤ 9/4 := (abs_add_le _ _).trans (by linarith [base_abs i j,scaled_noise_bound g hg i j])

theorem raw_good {n:ℕ}(g:Noise n)(hg:‖g‖ ≤ 4*(n+1:ℝ)):Good (raw g) := by
  have herr := scaled_noise_bound g hg
  constructor
  · intro i j hij hj
    have hne : i≠j := by intro h;subst j;omega
    have hnlt : ¬j.val < i.val := by omega
    simp [raw,bRow,lCol,base,maskNoise,crossNoise,baseB,hj.ne,hne,hnlt]
  · intro j hj
    have h:=herr (bRow j) (lCol j)
    have hc:base (bRow j) (lCol j)=2:=by simp [bRow,lCol,base,baseB,hj.ne]
    unfold raw
    rw [hc]
    linarith [neg_le_abs (η n*maskNoise g (bRow j) (lCol j))]
  · intro j hj
    have h:=herr (bRow j) (lCol j)
    have hc:base (bRow j) (lCol j)=2:=by simp [bRow,lCol,base,baseB,hj.ne]
    unfold raw
    rw [hc]
    linarith [le_abs_self (η n*maskNoise g (bRow j) (lCol j))]
  · intro i j hij hj
    have h:=herr (bRow i) (lCol j)
    have hne:i≠j:=by intro h;subst j;omega
    have hc:base (bRow i) (lCol j)= -1:=by simp [bRow,lCol,base,baseB,hj.ne,hne,hij]
    unfold raw
    rw [hc]
    linarith [le_abs_self (η n*maskNoise g (bRow i) (lCol j))]
  · intro i j hij hj
    have hne:i≠j:=by intro h;subst j;omega
    have hc:base (bRow i) (lCol j)= -1:=by simp [bRow,lCol,base,baseB,hj.ne,hne,hij]
    unfold raw
    rw [hc]
    apply (abs_add_le _ _).trans
    calc
      _ ≤ |(-1:ℝ)|+1/4:=add_le_add le_rfl (herr (bRow i) (lCol j))
      _=_:=by norm_num
  · intro i j hj
    unfold raw
    change |0+η n*maskNoise g (Sum.inl i) (lCol j)| ≤ 1/4
    simpa using herr (Sum.inl i) (lCol j)
  · intro i
    have h:=herr (bRow i) (lCol (Fin.last n))
    have hc:base (bRow i) (lCol (Fin.last n))=1:=by simp [bRow,lCol,base,baseB]
    unfold raw
    rw [hc]
    linarith [neg_le_abs (η n*maskNoise g (bRow i) (lCol (Fin.last n)))]

theorem trace_scale {n:ℕ}(A:Mat n)(t:ℝ)(ht:t≠0)(k:ℕ):
    trace (fun i j=>t*A i j) k = fun i j=>t*trace A k i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk:k < n
    · rw [trace,trace,dif_pos hk,dif_pos hk,ih]
      funext r c
      unfold step
      have he (x y:ℝ): (t*x)/(t*y)=x/y:=by rw [mul_div_mul_left _ _ ht]
      rw [he]
      ring
    · rw [trace,trace,dif_neg hk,dif_neg hk,ih]

theorem normalized_prefix {n:ℕ}(g:Noise n)(hg:‖g‖ ≤ 4*(n+1:ℝ))(k:ℕ)(hk:k < n)
    (r:Ix n)(hr:active k r)(hne:r≠bRow (⟨k,by omega⟩:Side n)):
    |trace (normalized g) k r (lCol ⟨k,by omega⟩)| < |trace (normalized g) k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)| := by
  have ht:0 < scale n:=by unfold scale;positivity
  unfold normalized
  rw [trace_scale _ _ ht.ne']
  simp only [abs_mul,abs_of_pos ht]
  exact mul_lt_mul_of_pos_left (strict_prefix_pivot _ (raw_good g hg) k hk r hr hne) ht

theorem normalized_last_candidate {n:ℕ}(g:Noise n)(hg:‖g‖ ≤ 4*(n+1:ℝ)):
    scale n*((3/4:ℝ)*(4/3)^n) ≤ |trace (normalized g) n (bRow (Fin.last n)) (lCol (Fin.last n))| := by
  have ht:0 < scale n:=by unfold scale;positivity
  unfold normalized
  rw [trace_scale _ _ ht.ne']
  simp only [abs_mul,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left ((growth_lower _ (raw_good g hg) n le_rfl (Fin.last n) (by simp)).trans (le_abs_self _)) ht.le

#print axioms normalized_model
#print axioms raw_good
#print axioms normalized_prefix
#print axioms normalized_last_candidate
end
end SymGEPPRecovery
