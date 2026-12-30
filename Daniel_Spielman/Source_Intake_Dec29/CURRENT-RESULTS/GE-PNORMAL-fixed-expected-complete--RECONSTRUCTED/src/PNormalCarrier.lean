import PNormalRenewal
import Mathlib.LinearAlgebra.Matrix.Notation
open scoped BigOperators
namespace PNormal
noncomputable section
set_option maxHeartbeats 3000000
/-- The actual remaining Schur block. Row zero is the carrier, every later
row is fresh. The last column is zero except for the carrier's value. -/
def state (k:ℕ)(z v y:ℝ) : Fin (k+1)→Fin (k+1)→ℝ := fun i j=>
  if j.val=k then (if i.val=0 then y else 0)
  else if i.val=0 then (if j.val=0 then v else 0)
  else if j.val+1=i.val then 1 else if j.val=i.val then z else 0

def freshIndex {k:ℕ}(i:Fin (k+1)):Fin (k+2):=if i.val=0 then 0 else i.succ

def schurCarrier {k:ℕ}(A:Fin (k+2)→Fin (k+2)→ℝ):Fin (k+1)→Fin (k+1)→ℝ:=
  fun i j=>A i.succ j.succ - A i.succ 0/A 0 0*A 0 j.succ

def schurFresh {k:ℕ}(A:Fin (k+2)→Fin (k+2)→ℝ):Fin (k+1)→Fin (k+1)→ℝ:=
  fun i j=>A (freshIndex i) j.succ - A (freshIndex i) 0/A 1 0*A 1 j.succ

lemma carrier_pivot (k:ℕ)(z v y:ℝ):state (k+1) z v y 0 0=v:=by simp [state]
lemma fresh_pivot (k:ℕ)(z v y:ℝ):state (k+1) z v y 1 0=1:=by simp [state]
lemma other_pivot_zero (k:ℕ)(z v y:ℝ)(i:Fin k):state (k+1) z v y i.succ.succ 0=0:=by simp [state]

theorem carrier_schur_exact (k:ℕ)(z v y:ℝ):schurCarrier (state (k+1) z v y)=state k z z (-y/v):=by
  funext i j
  by_cases hi:i.val=0 <;> by_cases hj:j.val=k <;> by_cases hJ:j.val=0 <;> by_cases hk:k=0 <;>
    simp [schurCarrier,state,hi,hj,hJ,hk,eq_comm,div_eq_mul_inv] <;> try omega <;> try simp_all <;> try ring <;> exact mul_comm _ _
  all_goals exact mul_comm _ _

theorem fresh_schur_exact (k:ℕ)(z v y:ℝ):schurFresh (state (k+1) z v y)=state k z (-v*z) y:=by
  funext i j
  by_cases hi:i.val=0 <;> by_cases hj:j.val=k <;> by_cases hJ:j.val=0 <;> by_cases hk:k=0 <;>
    simp [schurFresh,freshIndex,state,hi,hj,hJ,hk,eq_comm] <;> try omega <;> try simp_all <;> ring

def weight (p v:ℝ):ℝ:=|v|^p

theorem actual_column_weight (k:ℕ)(p z v y:ℝ)(hp:0<p) :
    ∑ i:Fin (k+2),weight p (state (k+1) z v y i 0)=weight p v+1:=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,carrier_pivot]
  have h:state (k+1) z v y (Fin.succ (0:Fin (k+1))) 0=1:=by simpa using fresh_pivot k z v y
  rw [h]
  simp [weight,other_pivot_zero,Real.zero_rpow hp.ne']

def actualP (p v:ℝ):ℝ:=weight p v/(weight p v+1)

def finalMean (p z:ℝ):ℕ→ℝ→ℝ→ℝ
  | 0, _, y => |y|
  | k + 1, v, y => actualP p v * finalMean p z k z (-y/v)+(1-actualP p v)*finalMean p z k (-v*z) y

lemma actualP_eq (p u v:ℝ)(l:ℕ)(hv:|v|=Real.exp (-u*l)) : actualP p v=reset p u l:=by
  unfold actualP weight reset
  rw [hv,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,show (-u*(l:ℝ))*p= -p*u*l by ring,add_comm _ (1:ℝ)]

/-- Exact expectation of the actual terminal Schur pivot on the bidiagonal
family. Both valid pivot choices and all their weights are checked above. -/
theorem finalMean_eq (p u:ℝ)(k l:ℕ)(v y:ℝ)(hv:|v|=Real.exp (-u*l)):
    finalMean p (Real.exp (-u)) k v y= |y| * mean p u k l:=by
  induction k generalizing l v y with
  |zero=>simp [finalMean,mean]
  |succ k ih=>
    rw [finalMean,mean,actualP_eq p u v l hv]
    have hreset : |Real.exp (-u)|=Real.exp (-u*(1:ℕ)):=by simp [abs_of_pos (Real.exp_pos _)]
    have hskip : |-v*Real.exp (-u)|=Real.exp (-u*(l+1:ℕ)):=by
      rw [abs_mul,abs_neg,hv,abs_of_pos (Real.exp_pos _),←Real.exp_add]
      congr 1; push_cast; ring
    rw [ih 1 _ _ hreset,ih (l+1) _ _ hskip]
    have hamp : |-y/v|= |y| * amp u l:=by
      rw [abs_div,abs_neg,hv,show -u*(l:ℝ)=-(u*l) by ring,Real.exp_neg,div_inv_eq_mul,amp]
    rw [hamp]
    unfold skip
    ring

/-- The initial actual matrix has a last column e₀, two bounded nonzeros
per row in the leading columns, so each absolute row sum is ≤2. -/
theorem initial_row_bound (k:ℕ)(z:ℝ)(hz:0≤z)(hz1:z≤1)(i:Fin (k+2)):
    ∑ j:Fin (k+2),|state (k+1) z z 1 i j|≤2:=by
  classical
  -- At most the diagonal and previous column can be nonzero, except row 0
  -- which has diagonal and the last column.
  have hpoint (j:Fin (k+2)) : |state (k+1) z z 1 i j|≤
    (if j=i then z else 0)+(if j.val+1=i.val ∨ (i.val=0∧j.val=k+1) then 1 else 0):=by
    unfold state
    split_ifs <;> simp_all [abs_of_nonneg hz] <;> try omega <;> try linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint j)
  -- use a unique index for the second nonzero
  let other:Fin (k+2):=if h:i.val=0 then ⟨k+1,by omega⟩ else ⟨i.val-1,by omega⟩
  have he (j:Fin (k+2)): (j.val+1=i.val ∨ i.val=0∧j.val=k+1)↔j=other:=by
    unfold other
    split_ifs with h <;> constructor <;> intro hj
    · apply Fin.ext; change j.val=k+1; omega
    · subst j; simp [h]
    · apply Fin.ext; change j.val=i.val-1; omega
    · subst j; simp;omega
  simp_rw [he] at hsum
  rw [Finset.sum_add_distrib] at hsum
  simp at hsum
  linarith

/-- Exact expected terminal-pivot magnitude on the fixed sparse bidiagonal
family grows exponentially for every fixed real p>0. -/
theorem actual_exponential (p:ℝ)(hp:0<p):∃ (z W:ℝ)(N:ℕ),0<z ∧ z<1 ∧ 1<W ∧ 0<N ∧ ∀ k:ℕ,W^k≤finalMean p z (k*N) z 1 := by
  obtain ⟨u,W,N,hu,hW,hN,hm⟩:=exponential_mean p hp
  let z:=Real.exp (-u)
  have hz:0<z:=Real.exp_pos _
  have hz1:z<1:=by dsimp [z];rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨z,W,N,hz,hz1,hW,hN,?_⟩
  intro k
  have h:=finalMean_eq p u (k*N) 1 z 1 (by simp [z,abs_of_pos hz])
  simpa [z,h,abs_one] using hm k
#print axioms actual_exponential
#print axioms carrier_schur_exact
#print axioms fresh_schur_exact
#print axioms actual_column_weight
#print axioms finalMean_eq
#print axioms initial_row_bound
end
end PNormal
