import HardCoreBridge
set_option autoImplicit false
namespace R72CountCDF
open R72Coupling R72HardCoreBridge

structure Outcome where
  first : Nat
  second : Nat
  mismatch : Nat
  weight : Nat

def liftOutcome (x y : Bool) (w : Nat) (o : Outcome) : Outcome :=
  ⟨(if x then 1 else 0)+o.first,(if y then 1 else 0)+o.second,
   (if x==y then 0 else 1)+o.mismatch,w*o.weight⟩

def outcomes {n : Nat} : Tree n → List Outcome
| .leaf => [⟨0,0,0,1⟩]
| .step a b c d t0 t1 t2 t3 =>
  (outcomes t0).map (liftOutcome false false a) ++
  (outcomes t1).map (liftOutcome false true b) ++
  (outcomes t2).map (liftOutcome true false c) ++
  (outcomes t3).map (liftOutcome true true d)

def sumOn (f : Outcome→Nat) : List Outcome → Nat
| [] => 0
| o::os => f o * o.weight + sumOn f os

theorem sum_append (f : Outcome→Nat) (xs ys : List Outcome) :
    sumOn f (xs++ys)=sumOn f xs+sumOn f ys := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn,ih,Nat.add_assoc]

theorem sum_mono (f g : Outcome→Nat) (xs : List Outcome)
    (h : ∀ o∈xs, f o≤g o) :
    sumOn f xs≤sumOn g xs := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    exact Nat.add_le_add
      (Nat.mul_le_mul_right x.weight (h x (by simp)))
      (ih (fun o ho => h o (by simp [ho])))

theorem sum_add (f g : Outcome→Nat) (xs : List Outcome) :
    sumOn (fun o => f o+g o) xs=sumOn f xs+sumOn g xs := by
  induction xs with
  | nil => rfl
  | cons o os ih => simp [sumOn,ih,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm]

theorem sum_mul (c : Nat) (f : Outcome→Nat) (xs : List Outcome) :
    sumOn (fun o => c*f o) xs=c*sumOn f xs := by
  induction xs with
  | nil => simp [sumOn]
  | cons o os ih => simp [sumOn,ih,Nat.mul_add,Nat.mul_assoc]

theorem lift_mass (x y : Bool) (w : Nat) (xs : List Outcome) :
    sumOn (fun _ => 1) (xs.map (liftOutcome x y w))
      = w*sumOn (fun _ => 1) xs := by
  induction xs with
  | nil => simp [sumOn]
  | cons o os ih => simp [sumOn,ih,liftOutcome,Nat.mul_add]

theorem lift_cost (x y : Bool) (w : Nat) (xs : List Outcome) :
    sumOn Outcome.mismatch (xs.map (liftOutcome x y w)) =
      w*(sumOn Outcome.mismatch xs+(if x==y then 0 else 1)*sumOn (fun _=>1) xs) := by
  induction xs with
  | nil => simp [sumOn]
  | cons o os ih =>
    cases x <;> cases y <;> simp [sumOn,ih,liftOutcome,Nat.mul_add,
      Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem mass_outcomes {n : Nat} (t : Tree n) :
    sumOn (fun _=>1) (outcomes t)=mass t := by
  induction t with
  | leaf => rfl
  | @step n a b c d t0 t1 t2 t3 i0 i1 i2 i3 =>
    simp [outcomes,mass,sum_append,lift_mass,i0,i1,i2,i3,weighted,Nat.add_assoc]

theorem cost_outcomes {n : Nat} (t : Tree n) :
    sumOn Outcome.mismatch (outcomes t)=cost t := by
  induction t with
  | leaf => rfl
  | @step n a b c d t0 t1 t2 t3 i0 i1 i2 i3 =>
    simp [outcomes,cost,sum_append,lift_cost,mass_outcomes,i0,i1,i2,i3,weighted,Nat.add_assoc]

def closeCounts (o : Outcome) : Prop :=
  o.first≤o.second+o.mismatch ∧ o.second≤o.first+o.mismatch

theorem lift_close (o : Outcome) (h : closeCounts o) (x y : Bool) (w : Nat) :
    closeCounts (liftOutcome x y w o) := by
  unfold closeCounts at *
  cases x <;> cases y <;> simp [liftOutcome] <;> omega

theorem outcomes_close {n : Nat} (t : Tree n) (o : Outcome) (h : o∈outcomes t) :
    closeCounts o := by
  induction t generalizing o with
  | leaf => simp [outcomes] at h; subst o; simp [closeCounts]
  | @step n a b c d t0 t1 t2 t3 i0 i1 i2 i3 =>
    simp only [outcomes,List.mem_append,List.mem_map] at h
    rcases h with ((h|h)|h)|h
    · rcases h with ⟨o',ho',rfl⟩
      exact lift_close o' (i0 o' ho') _ _ _
    · rcases h with ⟨o',ho',rfl⟩
      exact lift_close o' (i1 o' ho') _ _ _
    · rcases h with ⟨o',ho',rfl⟩
      exact lift_close o' (i2 o' ho') _ _ _
    · rcases h with ⟨o',ho',rfl⟩
      exact lift_close o' (i3 o' ho') _ _ _

def cdf (threshold : Nat) (sel : Outcome→Nat) (o : Outcome) : Nat :=
  if sel o≤threshold then 1 else 0

theorem point_cdf (o : Outcome) (h : closeCounts o) (k δ : Nat) :
    δ*cdf k Outcome.first o≤δ*cdf (k+δ) Outcome.second o+o.mismatch := by
  by_cases ha : o.first≤k
  · by_cases hb : o.second≤k+δ
    · simp [cdf,ha,hb]
    · have H : δ≤o.mismatch := by unfold closeCounts at h; omega
      simpa [cdf,ha,hb] using H
  · simp [cdf,ha]

theorem point_cdf_reverse (o : Outcome) (h : closeCounts o) (k δ : Nat) :
    δ*cdf k Outcome.second o≤δ*cdf (k+δ) Outcome.first o+o.mismatch := by
  by_cases ha : o.second≤k
  · by_cases hb : o.first≤k+δ
    · simp [cdf,ha,hb]
    · have H : δ≤o.mismatch := by unfold closeCounts at h; omega
      simpa [cdf,ha,hb] using H
  · simp [cdf,ha]

/-- Finite CDF sandwich with exact expected Hamming cost. This supplies a
fully finite transfer inequality for a separately proved scalar count CLT;
no probability/analysis library or CLT is assumed in this theorem. -/
theorem cdf_forward {n : Nat} (t : Tree n) (k δ : Nat) :
    δ*sumOn (cdf k Outcome.first) (outcomes t) ≤
      δ*sumOn (cdf (k+δ) Outcome.second) (outcomes t)+cost t := by
  have H := sum_mono
    (fun o => δ*cdf k Outcome.first o)
    (fun o => δ*cdf (k+δ) Outcome.second o+o.mismatch)
    (outcomes t) (fun o ho => point_cdf o (outcomes_close t o ho) k δ)
  simpa [sum_mul,sum_add,cost_outcomes] using H

theorem cdf_reverse {n : Nat} (t : Tree n) (k δ : Nat) :
    δ*sumOn (cdf k Outcome.second) (outcomes t) ≤
      δ*sumOn (cdf (k+δ) Outcome.first) (outcomes t)+cost t := by
  have H := sum_mono
    (fun o => δ*cdf k Outcome.second o)
    (fun o => δ*cdf (k+δ) Outcome.first o+o.mismatch)
    (outcomes t) (fun o ho => point_cdf_reverse o (outcomes_close t o ho) k δ)
  simpa [sum_mul,sum_add,cost_outcomes] using H

def countOnes : List Bool → Nat
| [] => 0
| x::xs => (if x then 1 else 0)+countOnes xs

def foldWords : Nat → (List Bool→Nat) → Nat
| 0,f => f []
| n+1,f => foldWords n (fun w=>f (false::w))+foldWords n (fun w=>f (true::w))

theorem fold_words_add (n : Nat) (f g : List Bool→Nat) :
    foldWords n (fun w=>f w+g w)=foldWords n f+foldWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp [foldWords,ih,Nat.add_assoc,Nat.add_left_comm]

theorem fold_words_mul (n c : Nat) (f : List Bool→Nat) :
    foldWords n (fun w=>c*f w)=c*foldWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [foldWords,ih,Nat.mul_add]

theorem fold_words_congr (n : Nat) (f g : List Bool→Nat)
    (h : ∀ w, w.length=n→f w=g w) : foldWords n f=foldWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [foldWords]
    rw [ih _ _ (fun w hw => h (false::w) (by simp [hw])),
      ih _ _ (fun w hw => h (true::w) (by simp [hw]))]

theorem first_lift (g : Nat→Nat) (x y : Bool) (w : Nat) (xs : List Outcome) :
    sumOn (fun o=>g o.first) (xs.map (liftOutcome x y w)) =
    w*sumOn (fun o=>g ((if x then 1 else 0)+o.first)) xs := by
  induction xs with
  | nil => simp [sumOn]
  | cons o os ih =>
    simp [sumOn,ih,liftOutcome,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm]

theorem second_lift (g : Nat→Nat) (x y : Bool) (w : Nat) (xs : List Outcome) :
    sumOn (fun o=>g o.second) (xs.map (liftOutcome x y w)) =
    w*sumOn (fun o=>g ((if y then 1 else 0)+o.second)) xs := by
  induction xs with
  | nil => simp [sumOn]
  | cons o os ih =>
    simp [sumOn,ih,liftOutcome,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm]

/-- Every nonnegative statistic of the first-coordinate occupation count can
equivalently be evaluated using its exact word marginal, rather than tree outcomes. -/
theorem first_stat {n : Nat} (t : Tree n) (g : Nat→Nat) :
    sumOn (fun o=>g o.first) (outcomes t) =
    foldWords n (fun w=>g (countOnes w)*firstMass t w) := by
  induction t generalizing g with
  | leaf => simp [outcomes,sumOn,foldWords,countOnes,firstMass]
  | @step n a b c d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    simp only [outcomes,sum_append,first_lift,ih0,ih1,
      Bool.false_eq_true,↓reduceIte,Nat.zero_add,foldWords,countOnes,firstMass]
    have H0 : foldWords n (fun w => g (countOnes w) * (a*firstMass t0 w+b*firstMass t1 w)) =
        a*foldWords n (fun w=>g (countOnes w)*firstMass t0 w) +
        b*foldWords n (fun w=>g (countOnes w)*firstMass t1 w) := by
      simp [Nat.mul_add,fold_words_add,fold_words_mul,Nat.mul_left_comm]
    have H1 : foldWords n (fun w => g (1+countOnes w) * (c*firstMass t2 w+d*firstMass t3 w)) =
        c*foldWords n (fun w=>g (1+countOnes w)*firstMass t2 w) +
        d*foldWords n (fun w=>g (1+countOnes w)*firstMass t3 w) := by
      simp [Nat.mul_add,fold_words_add,fold_words_mul,Nat.mul_left_comm]
    rw [ih2 (fun x=>g (1+x)),ih3 (fun x=>g (1+x)),H0,H1]
    omega

theorem second_stat {n : Nat} (t : Tree n) (g : Nat→Nat) :
    sumOn (fun o=>g o.second) (outcomes t) =
    foldWords n (fun w=>g (countOnes w)*secondMass t w) := by
  induction t generalizing g with
  | leaf => simp [outcomes,sumOn,foldWords,countOnes,secondMass]
  | @step n a b c d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    simp only [outcomes,sum_append,second_lift,ih0,ih2,
      Bool.false_eq_true,↓reduceIte,Nat.zero_add,foldWords,countOnes,secondMass]
    have H0 : foldWords n (fun w => g (countOnes w) * (a*secondMass t0 w+c*secondMass t2 w)) =
        a*foldWords n (fun w=>g (countOnes w)*secondMass t0 w) +
        c*foldWords n (fun w=>g (countOnes w)*secondMass t2 w) := by
      simp [Nat.mul_add,fold_words_add,fold_words_mul,Nat.mul_left_comm]
    have H1 : foldWords n (fun w => g (1+countOnes w) * (b*secondMass t1 w+d*secondMass t3 w)) =
        b*foldWords n (fun w=>g (1+countOnes w)*secondMass t1 w) +
        d*foldWords n (fun w=>g (1+countOnes w)*secondMass t3 w) := by
      simp [Nat.mul_add,fold_words_add,fold_words_mul,Nat.mul_left_comm]
    rw [ih1 (fun x=>g (1+x)),ih3 (fun x=>g (1+x)),H0,H1]
    omega

def hardCount (a b : Nat) (xs : List Bool) (threshold : Nat) : Nat :=
  foldWords xs.length (fun w => if countOnes w≤threshold then wordWeight a b xs 0 w else 0)

def iidCount (D q n threshold : Nat) : Nat :=
  foldWords n (fun w => if countOnes w≤threshold then binWeight D q w else 0)

/-- Exact transfer of first CDF to the original hard-core partition. -/
theorem hard_cdf_exact (a b D : Nat) (hb : 0<b) (hq : a+b∣D)
    (xs : List Bool) (hC : Common a b D xs) (k : Nat) :
    R72HardCore.Z a b xs 0 * sumOn (cdf k Outcome.first) (outcomes (build a b D xs 0)) =
      D^xs.length*hardCount a b xs k := by
  unfold cdf hardCount
  rw [first_stat _ (fun m=>if m≤k then 1 else 0)]
  rw [←fold_words_mul,←fold_words_mul]
  apply fold_words_congr
  intro w _
  have H := first_marginal_exact a b D hb hq xs 0 hC w
  by_cases hw : countOnes w≤k
  · simpa [hw] using H
  · simp [hw]

theorem iid_cdf_exact (a b D : Nat) (hb : 0<b) (hq : a+b∣D)
    (xs : List Bool) (hC : Common a b D xs) (k : Nat) :
    sumOn (cdf k Outcome.second) (outcomes (build a b D xs 0)) =
      iidCount D (qnum a b D) xs.length k := by
  unfold cdf iidCount
  rw [second_stat _ (fun m=>if m≤k then 1 else 0)]
  apply fold_words_congr
  intro w hw
  have H := second_marginal_exact a b D hb hq xs 0 hC w hw
  by_cases hk : countOnes w≤k <;> simp [hk,H]

/-- Direct CDF sandwich for the explicit finite hard-core law versus the
iid Bernoulli count. Both inequalities are entirely arithmetic and finite.
The discrepancy error is the explicit mismatch-cost bound from the
constructed tree. Division by the positive normalizers yields the usual
shifted CDF comparison. -/
theorem hard_iid_cdf (a b : Nat) (hb : 0<b) (xs : List Bool) (k δ : Nat) :
    let D := denominator a b xs
    let q := qnum a b D
    let E := enum a b D
    let K := knum a b D
    let Z := R72HardCore.Z a b xs 0
    let B := ((E+K)*xs.length+q*forbidden xs)
    D*δ*D^xs.length*hardCount a b xs k ≤
      D*δ*Z*iidCount D q xs.length (k+δ)+Z*B*D^xs.length ∧
    D*δ*Z*iidCount D q xs.length k ≤
      D*δ*D^xs.length*hardCount a b xs (k+δ)+Z*B*D^xs.length := by
  dsimp only
  let D := denominator a b xs
  let q := qnum a b D
  let E := enum a b D
  let K := knum a b D
  let Z := R72HardCore.Z a b xs 0
  let B := ((E+K)*xs.length+q*forbidden xs)
  let t := build a b D xs 0
  have hq := denominator_q a b xs
  have hC := denominator_common a b xs
  have hf0 := hard_cdf_exact a b D hb hq xs hC k
  have hf1 := hard_cdf_exact a b D hb hq xs hC (k+δ)
  have hi0 := iid_cdf_exact a b D hb hq xs hC k
  have hi1 := iid_cdf_exact a b D hb hq xs hC (k+δ)
  have H := complete_finite_coupling a b hb xs
  dsimp only at H
  have hcost := H.2.2.2.2.2.2.2
  change D*cost t≤B*D^xs.length at hcost
  change Z*sumOn (cdf k Outcome.first) (outcomes t)=D^xs.length*hardCount a b xs k at hf0
  change Z*sumOn (cdf (k+δ) Outcome.first) (outcomes t)=D^xs.length*hardCount a b xs (k+δ) at hf1
  change sumOn (cdf k Outcome.second) (outcomes t)=iidCount D q xs.length k at hi0
  change sumOn (cdf (k+δ) Outcome.second) (outcomes t)=iidCount D q xs.length (k+δ) at hi1
  constructor
  · have h := Nat.mul_le_mul_left (D*Z) (cdf_forward t k δ)
    have h2 := Nat.mul_le_mul_left Z hcost
    rw [hi1] at h
    have H1 : (D*δ)*(D^xs.length*hardCount a b xs k) ≤
          D*δ*Z*iidCount D q xs.length (k+δ)+Z*(D*cost t) := by
      rw[←hf0]
      simpa [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    have H2 := Nat.le_trans H1 (Nat.add_le_add_left h2 (D*δ*Z*iidCount D q xs.length (k+δ)))
    simpa [Nat.mul_assoc] using H2
  · have h := Nat.mul_le_mul_left (D*Z) (cdf_reverse t k δ)
    have h2 := Nat.mul_le_mul_left Z hcost
    rw [hi0] at h
    have H1 : D*δ*Z*iidCount D q xs.length k ≤
          (D*δ)*(D^xs.length*hardCount a b xs (k+δ))+Z*(D*cost t) := by
      rw[←hf1]
      simpa [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    have H2 := Nat.le_trans H1 (Nat.add_le_add_left h2 ((D*δ)*(D^xs.length*hardCount a b xs (k+δ))))
    simpa [Nat.mul_assoc] using H2

end R72CountCDF
