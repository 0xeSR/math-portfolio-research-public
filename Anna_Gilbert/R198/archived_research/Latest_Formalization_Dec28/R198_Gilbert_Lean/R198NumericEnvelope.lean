import R198TraceBits
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R198NumericEnvelope
open GilbertQ3 GilbertCachedDP GilbertDPBacktrack GilbertDPSize R198TraceBits GilbertOptimalRepair GilbertPlanMetric
variable {V : Type}

theorem actual_raw_bounded (io ser : Bool) (p q : Plan) (C c : Nat) (hc : c≤C) :
    BoundedRow (weightSum p+weightSum q) (raw ser (rows (cache io C p)) (rows (cache io C q)) c) := by
  intro i hi
  unfold raw at hi
  obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp hi
  have hA : a≤c := by have h:=List.mem_range.mp ha;omega
  exact bounded_combine ser _ _ _ _ (bounded_cached io p C a (by omega))
    (bounded_cached io q C (c-a) (by omega)) i hm

def joinTemps (i j : Bin) : List Nat :=
  [i.lo,i.hi,j.lo,j.hi,i.lo-j.hi,j.lo-i.hi,i.hi+j.hi]

theorem joinTemps_bound (D : Nat) (i j : Bin) (hi : BoundedBin D i) (hj : BoundedBin D j) :
    ∀ x∈joinTemps i j,x≤2*D := by
  intro x hx
  unfold BoundedBin at hi hj
  simp [joinTemps] at hx
  rcases hx with h|h|h|h|h|h|h <;> subst x <;> omega

def splitTemps (i j : Bin) (t : Nat) : List Nat :=
  let m:=max i.lo (max j.lo t)
  let d:=if j.ray then m else j.hi
  let x:=max i.lo (max (j.lo-t) (t-d))
  let y:=max j.lo (max (x-t) (t-x))
  [i.lo,i.hi,j.lo,j.hi,t,m,d,j.lo-t,t-d,x,x-t,t-x,y]

theorem splitTemps_bound (D : Nat) (i j : Bin) (t : Nat)
    (hi : BoundedBin D i) (hj : BoundedBin D j) (ht : t≤D) :
    ∀ n∈splitTemps i j t,n≤D := by
  intro n hn
  unfold BoundedBin at hi hj
  by_cases hr:j.ray=true
  · simp [splitTemps,hr] at hn
    omega
  · simp [splitTemps,hr] at hn
    omega

def triangleTemps (a b t : Nat) : List Nat := [a,b,t,b+t,a+t,a+b]

theorem triangleTemps_bound (D a b t : Nat) (ha : a≤D) (hb : b≤D) (ht : t≤D) :
    ∀ n∈triangleTemps a b t,n≤2*D := by
  intro n hn
  simp [triangleTemps] at hn
  rcases hn with h|h|h|h|h|h <;> subst n <;> omega

theorem maxInput_power (B : Nat) (w : V→V→Nat) (E : EList V)
    (h : ∀ e∈E,w e.1 e.2≤2^B) : maxInput w E≤2^B := by
  induction E with
  | nil=>
    change 1≤2^B
    have hh:0<2^B:=Nat.pow_pos (by decide)
    omega
  | cons e E ih=>
    exact Nat.max_le.mpr ⟨h e (by simp),ih (fun e he=>h e (by simp [he]))⟩

def numericEnvelope (B : Nat) (p : Plan) (C : Nat) : Nat :=
  max (weightSum p) (max (C+1) (2^B))

def wordWidth (B : Nat) (p : Plan) (C : Nat) : Nat :=
  B+GilbertIntervalConnection.leaves p+C+3

theorem envelope_power (B : Nat) (p : Plan) (C : Nat) (h : AllWeightsLe (2^B) p) :
    2*numericEnvelope B p C < 2^wordWidth B p C := by
  let k:=B+GilbertIntervalConnection.leaves p+C+1
  have hS:=weightSum_power B p h
  have h1 : weightSum p≤2^k :=
    Nat.le_trans hS (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega))
  have h2 : C+1≤2^k :=
    Nat.le_trans (nat_le_pow_two (C+1)) (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega))
  have h3 : 2^B≤2^k := Nat.pow_le_pow_right (by decide) (by dsimp [k];omega)
  have hD : numericEnvelope B p C≤2^k := Nat.max_le.mpr ⟨h1,Nat.max_le.mpr ⟨h2,h3⟩⟩
  have hh : wordWidth B p C=k+2 := rfl
  rw [hh,Nat.pow_add]
  have hz:0<2^k:=Nat.pow_pos (by decide)
  change _<2^k*4
  omega

theorem envelope_bits (B : Nat) (p : Plan) (C n : Nat)
    (h : AllWeightsLe (2^B) p) (hn : n≤2*numericEnvelope B p C) :
    n<2^wordWidth B p C := Nat.lt_of_le_of_lt hn (envelope_power B p C h)

theorem cached_word_bound (B : Nat) (io : Bool) (p : Plan) (C c : Nat)
    (h : AllWeightsLe (2^B) p) (hc : c≤C) (i : Bin)
    (hi : i∈GilbertQ3.read (rows (cache io C p)) c) :
    i.lo<2^wordWidth B p C ∧ i.hi<2^wordWidth B p C := by
  have hI:=bounded_cached io p C c hc i hi
  unfold BoundedBin at hI
  have hd : weightSum p≤numericEnvelope B p C := Nat.le_max_left _ _
  exact ⟨envelope_bits B p C i.lo h (by omega),envelope_bits B p C i.hi h (by omega)⟩

#print axioms actual_raw_bounded
#print axioms joinTemps_bound
#print axioms splitTemps_bound
#print axioms triangleTemps_bound
#print axioms maxInput_power
#print axioms envelope_power
#print axioms envelope_bits
#print axioms cached_word_bound
end R198NumericEnvelope

