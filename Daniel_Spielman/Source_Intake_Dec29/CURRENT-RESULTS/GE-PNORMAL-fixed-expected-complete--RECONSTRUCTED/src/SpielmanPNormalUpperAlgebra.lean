import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

open Finset
open scoped NNReal
namespace PNormalUpper
noncomputable section
variable {I J:Type*} [DecidableEq I] [DecidableEq J]

def power (p:ℝ)(x:ℝ):ℝ≥0 := ‖x‖₊ ^ p

lemma power_zero {p:ℝ}(hp:0<p):power p 0=0 := by simp [power,hp.ne']
lemma power_ne_zero {p x:ℝ}(hx:x≠0):power p x≠0 := by
  unfold power
  exact ne_of_gt (NNReal.rpow_pos (nnnorm_pos.mpr hx))

lemma power_mul (p x y:ℝ):power p (x*y)=power p x*power p y := by
  simp [power,NNReal.mul_rpow]

lemma power_div (p x y:ℝ):power p (x/y)=power p x/power p y := by
  simp [power,div_eq_mul_inv,NNReal.mul_rpow,NNReal.inv_rpow]

lemma power_sub_bound {p:ℝ}(hp:1≤p)(x y:ℝ):
    power p (x-y)≤(2:ℝ≥0)^(p-1)*(power p x+power p y) := by
  unfold power
  exact (NNReal.rpow_le_rpow (nnnorm_sub_le _ _) (by linarith)).trans
    (NNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)

def column (p:ℝ)(A:I→J→ℝ)(R:Finset I)(j:J):ℝ≥0 :=
  ∑ r∈R,power p (A r j)

def weight (p:ℝ)(A:I→J→ℝ)(R:Finset I)(j:J)(i:I):ℝ≥0 :=
  power p (A i j)/column p A R j

def mult (A:I→J→ℝ)(i r:I)(j:J):ℝ := A r j/A i j

def schur (A:I→J→ℝ)(i:I)(j:J):I→J→ℝ :=
  fun r k=>A r k-mult A i r j*A i k

def rowEnergy (p:ℝ)(A:I→J→ℝ)(i:I)(C:Finset J):ℝ≥0 :=
  ∑ k∈C,power p (A i k)

def energy (p:ℝ)(A:I→J→ℝ)(R:Finset I)(C:Finset J):ℝ≥0 :=
  ∑ i∈R,rowEnergy p A i C

def multEnergy (p:ℝ)(A:I→J→ℝ)(R:Finset I)(i:I)(j:J):ℝ≥0 :=
  ∑ r∈R.erase i,power p (mult A i r j)

lemma sum_weight (p:ℝ)(A:I→J→ℝ)(R:Finset I)(j:J)
    (hT:column p A R j≠0): (∑ i∈R,weight p A R j i)=1 := by
  unfold weight
  rw [←Finset.sum_div]
  exact div_self hT

lemma sum_weight_le (p:ℝ)(A:I→J→ℝ)(R:Finset I)(j:J):
    (∑ i∈R,weight p A R j i)≤1 := by
  by_cases hT:column p A R j=0
  · simp [weight,hT]
  · rw [sum_weight _ _ _ _ hT]

lemma weighted_mult_bound {p:ℝ}(hp:0<p)(A:I→J→ℝ)(R:Finset I)(j:J)(i r:I):
    weight p A R j i*power p (mult A i r j)≤power p (A r j)/column p A R j := by
  unfold weight mult
  by_cases hi:A i j=0
  · simp [hi,power_zero hp]
  · rw [power_div]
    by_cases ht:column p A R j=0
    · simp [ht]
    · have hi' := power_ne_zero (p:=p) hi
      apply le_of_eq
      calc
        _ = (power p (A r j)/column p A R j)*(power p (A i j)/power p (A i j)) := by
          simp only [div_eq_mul_inv]; ring
        _ = _ := by rw [div_self hi',mul_one]

lemma full_weighted_mult (p:ℝ)(hp:0<p)(A:I→J→ℝ)(R:Finset I)(j:J)(i:I):
    weight p A R j i*(∑ r∈R,power p (mult A i r j))≤1 := by
  rw [Finset.mul_sum]
  calc
    _≤∑ r∈R,power p (A r j)/column p A R j :=
      sum_le_sum (fun r _=>weighted_mult_bound hp A R j i r)
    _≤1:=sum_weight_le p A R j

theorem weighted_multiplier_energy (p:ℝ)(hp:0<p)(A:I→J→ℝ)(R:Finset I)(j:J):
    (∑ i∈R,weight p A R j i*multEnergy p A R i j)≤R.card := by
  calc
    _≤∑ _i∈R,(1:ℝ≥0):=by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (full_weighted_mult p hp A R j i)
      apply mul_le_mul_left'
      unfold multEnergy
      exact sum_le_sum_of_subset (erase_subset i R)
    _=_:=by simp

lemma energy_subset (p:ℝ)(A:I→J→ℝ){R R':Finset I}{C C':Finset J}
    (hR:R'⊆R)(hC:C'⊆C):energy p A R' C'≤energy p A R C := by
  unfold energy
  calc
    _≤∑ i∈R',rowEnergy p A i C:=sum_le_sum (fun i _=>sum_le_sum_of_subset hC)
    _≤_:=sum_le_sum_of_subset hR

lemma weighted_schur_row {p:ℝ}(hp:1≤p)(A:I→J→ℝ)(R:Finset I)(C:Finset J)(j:J)(i:I):
    weight p A R j i*energy p (schur A i j) R C ≤
      (2:ℝ≥0)^(p-1)*(weight p A R j i*energy p A R C+rowEnergy p A i C) := by
  let w:=weight p A R j i
  let b:=(2:ℝ≥0)^(p-1)
  change w*energy p (schur A i j) R C≤ b*(w*energy p A R C+rowEnergy p A i C)
  calc
    _ = ∑ r∈R,∑ k∈C,w*power p (schur A i j r k) := by
      simp [energy,rowEnergy,Finset.mul_sum]
    _≤∑ r∈R,∑ k∈C, b*(w*power p (A r k)+w*power p (mult A i r j)*power p (A i k)):=by
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro k hk
      have hh := mul_le_mul_left' (power_sub_bound hp (A r k) (mult A i r j*A i k)) w
      rw [power_mul] at hh
      dsimp [schur]
      exact hh.trans_eq (by ring)
    _=∑ r∈R,b*(w*rowEnergy p A r C+(w*power p (mult A i r j))*rowEnergy p A i C):=by
      apply sum_congr rfl
      intro r hr
      unfold rowEnergy
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    _=b*(w*energy p A R C+(w*(∑ r∈R,power p (mult A i r j)))*rowEnergy p A i C):=by
      unfold energy
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum]
    _≤_:=by
      apply mul_le_mul_left'
      apply add_le_add le_rfl
      exact mul_le_of_le_one_left' (full_weighted_mult p (by linarith) A R j i)

theorem weighted_schur_energy (p:ℝ)(hp:1≤p)(A:I→J→ℝ)(R:Finset I)(C:Finset J)(j:J):
    (∑ i∈R,weight p A R j i*energy p (schur A i j) (R.erase i) (C.erase j))≤
      (2:ℝ≥0)^p * energy p A R C := by
  calc
    _≤∑ i∈R,(2:ℝ≥0)^(p-1)*(weight p A R j i*energy p A R C+rowEnergy p A i C):=by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (weighted_schur_row hp A R C j i)
      exact mul_le_mul_left' (energy_subset _ _ (erase_subset _ _) (erase_subset _ _)) _
    _=(2:ℝ≥0)^(p-1)*((∑ i∈R,weight p A R j i)*energy p A R C+energy p A R C):=by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
      rfl
    _≤(2:ℝ≥0)^(p-1)*(1*energy p A R C+energy p A R C):=
      mul_le_mul_left' (add_le_add (mul_le_mul_right' (sum_weight_le _ _ _ _) _) le_rfl) _
    _=(2:ℝ≥0)^p*energy p A R C:=by
      rw [one_mul,←two_mul,←mul_assoc]
      have he : (2:ℝ≥0)^(p-1)*2=(2:ℝ≥0)^p := by
        calc
          _=(2:ℝ≥0)^(p-1)*(2:ℝ≥0)^(1:ℝ):=by rw [NNReal.rpow_one]
          _=_:=by rw [←NNReal.rpow_add (by norm_num),sub_add_cancel]
      rw [he]

theorem weighted_row_energy (p:ℝ)(A:I→J→ℝ)(R:Finset I)(C:Finset J)(j:J):
    (∑ i∈R,weight p A R j i*rowEnergy p A i C)≤energy p A R C := by
  unfold energy
  apply sum_le_sum
  intro i hi
  apply mul_le_of_le_one_left'
  exact (single_le_sum (fun _ _=>zero_le _) hi).trans (sum_weight_le _ _ _ _)

#print axioms weighted_multiplier_energy
#print axioms weighted_schur_energy
#print axioms weighted_row_energy
end
end PNormalUpper
