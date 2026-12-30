import BellQuadratic
namespace DualRail

theorem sR_le (L : List α) (f g : α→Rat) (h : ∀ x∈L,f x≤g x) : sR L f≤sR L g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [sR_cons]; grind

def Vect (k : Nat) := Fin k → Fin k → Fin k → Rat
abbrev CVect (k : Nat) := Vect k × Vect k

def qA (k : Nat) (v : Vect k) := sum3 k (fun r a b=>v r a b*BellA k v r a b)
def qB (k : Nat) (v : Vect k) := sum3 k (fun r a b=>v r a b*BellB k v r a b)
def qAc (k : Nat) (v : CVect k) := qA k v.1+qA k v.2
def qBc (k : Nat) (v : CVect k) := qB k v.1+qB k v.2
def normC (k : Nat) (v : CVect k) := normS k v.1+normS k v.2

theorem bell_two_expectation (k : Nat) (hk : 0<k) (v : Vect k) : qA k v+qB k v≤(1+1/(k:Rat))*normS k v := by
  have h := actual_Bell_projector_quadratic_bound k hk v
  have he : sum3 k (fun r a b=>v r a b*(BellA k v r a b+BellB k v r a b)) = qA k v+qB k v := by
    calc
      _ = sum3 k (fun r a b=>v r a b*BellA k v r a b+v r a b*BellB k v r a b) := by apply sum3_ext; intro r a b; rw [Rat.mul_add]
      _ = _ := sum3_add ..
  rwa [he] at h

theorem bell_two_complex (k : Nat) (hk : 0<k) (v : CVect k) : qAc k v+qBc k v≤(1+1/(k:Rat))*normC k v := by
  have h1:=bell_two_expectation k hk v.1; have h2:=bell_two_expectation k hk v.2
  unfold qAc qBc normC; grind

def expectA (k : Nat) (L : List α) (w : α→Rat) (v : α→CVect k) := sR L (fun i=>w i*qAc k (v i))
def expectB (k : Nat) (L : List α) (w : α→Rat) (v : α→CVect k) := sR L (fun i=>w i*qBc k (v i))
def traceEns (k : Nat) (L : List α) (w : α→Rat) (v : α→CVect k) := sR L (fun i=>w i*normC k (v i))

theorem exact_two_extension_fidelity (k : Nat) (hk : 0<k) (L : List α) (w : α→Rat) (v : α→CVect k)
    (hw : ∀ i∈L,0≤w i) : expectA k L w v+expectB k L w v≤(1+1/(k:Rat))*traceEns k L w v := by
  unfold expectA expectB traceEns
  calc
    _ = sR L (fun i=>w i*(qAc k (v i)+qBc k (v i))) := by rw [←sR_add]; apply sR_congr; intro i _; rw [Rat.mul_add]
    _ ≤ sR L (fun i=>w i*((1+1/(k:Rat))*normC k (v i))) := by apply sR_le; intro i hi; exact Rat.mul_le_mul_of_nonneg_left (bell_two_complex k hk (v i)) (hw i hi)
    _ = _ := by rw [←sR_mul]; apply sR_congr; intro i _; grind

-- A normalized symmetric two-extension with rational complex amplitudes (finite nonnegative ensemble)
-- cannot have single receiver Bell fidelity above half the sharp projector bound.
theorem actual_symmetric_extension_Bell_ceiling (k : Nat) (hk : 0<k) (L : List α) (w : α→Rat) (v : α→CVect k)
    (hw : ∀ i∈L,0≤w i) (ht : traceEns k L w v=1) (hsym : expectA k L w v=expectB k L w v) :
    expectA k L w v≤(1+1/(k:Rat))/2 := by
  have h := exact_two_extension_fidelity k hk L w v hw
  rw [ht,Rat.mul_one,←hsym] at h
  grind

end DualRail
