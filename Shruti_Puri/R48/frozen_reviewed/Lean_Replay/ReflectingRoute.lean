import Std
set_option autoImplicit false
namespace ReflectingRoute

def site (n q : Nat) : Nat := if q < n then q else 2*n-1-q
def phaseStep (n q : Nat) : Nat := if q+1 < 2*n then q+1 else 0
def route (n p k : Nat) : Nat :=
  if k % 2 = p % 2 then (if k+1 < n then k+1 else k) else k-1

theorem phase_step (n q : Nat) (hn : 0<n) (hq : q<2*n) :
    site n (phaseStep n q) = route n q (site n q) := by
  unfold phaseStep site route
  split <;> split <;> split <;> (repeat' first | omega | split)

theorem phase_step_parity (n q : Nat) (_hn : 0<n) (hq : q<2*n) :
    phaseStep n q % 2 = (q+1)%2 := by
  unfold phaseStep
  split <;> omega

theorem phase_step_lt (n q : Nat) (hn : 0<n) (_hq : q<2*n) :
    phaseStep n q < 2*n := by
  unfold phaseStep
  split <;> omega

def phase (n a t : Nat) : Nat := (a+t) % (2*n)

theorem phase_lt (n a t : Nat) (hn : 0<n) : phase n a t < 2*n := by
  exact Nat.mod_lt _ (by omega)

theorem phase_succ (n a t : Nat) (hn : 0<n) :
    phase n a (t+1) = phaseStep n (phase n a t) := by
  unfold phase
  rw [← Nat.add_assoc, ← Nat.mod_add_mod]
  have h : (a+t) % (2*n) < 2*n := Nat.mod_lt _ (by omega)
  unfold phaseStep
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have e : (a+t) % (2*n) + 1 = 2*n := by omega
    rw [e, Nat.mod_self]

theorem phase_parity (n a t : Nat) (hn : 0<n) :
    phase n a t % 2 = (a+t)%2 := by
  induction t with
  | zero =>
    unfold phase
    have h := Nat.mod_add_div a (2*n)
    have hmod : (a % (2*n)) % 2 = a%2 := by
      have hx : 2*n*(a/(2*n)) = 2*(n*(a/(2*n))) := by rw [Nat.mul_assoc]
      omega
    simp [hmod]
  | succ t ih =>
    rw [phase_succ n a t hn, phase_step_parity n _ hn (phase_lt n a t hn)]
    omega

def position (n p i : Nat) : Nat → Nat
  | 0 => i
  | t+1 => route n (p+t) (position n p i t)

def start (n p i : Nat) : Nat := if i%2=p%2 then i else 2*n-1-i

theorem start_lt (n p i : Nat) (hi : i<n) : start n p i < 2*n := by
  unfold start
  split <;> omega

theorem start_site (n p i : Nat) (hi : i<n) : site n (start n p i)=i := by
  unfold start site
  split <;> (repeat' first | omega | split)

theorem start_parity (n p i : Nat) (hi : i<n) : start n p i % 2 = p % 2 := by
  unfold start
  split <;> omega

theorem position_phase (n p i t : Nat) (hi : i<n) :
    position n p i t = site n (phase n (start n p i) t) := by
  have hn : 0<n := by omega
  induction t with
  | zero =>
    simp only [position, phase, Nat.add_zero, Nat.mod_eq_of_lt (start_lt n p i hi)]
    exact (start_site n p i hi).symm
  | succ t ih =>
    rw [position, ih, phase_succ n _ t hn, phase_step n _ hn (phase_lt n _ t hn)]
    have hp := phase_parity n (start n p i) t hn
    have hs := start_parity n p i hi
    unfold route
    have he : (p+t)%2 = phase n (start n p i) t %2 := by omega
    rw [he]

theorem cycle_return (n p i : Nat) (hi : i<n) : position n p i (2*n)=i := by
  rw [position_phase _ _ _ _ hi]
  unfold phase
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (start_lt n p i hi), start_site _ _ _ hi]

theorem site_preimages (n j q : Nat) (hj : j<n) (hq : q<2*n) :
    site n q = j ↔ q=j ∨ q=2*n-1-j := by
  unfold site
  split <;> omega

theorem phase_formula (n a t : Nat) (ha : a<2*n) (ht : t<2*n) :
    phase n a t = if a+t<2*n then a+t else a+t-2*n := by
  unfold phase
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

def timeOf (n a q : Nat) : Nat := if a≤q then q-a else q+2*n-a

theorem time_lt (n a q : Nat) (ha : a<2*n) (hq : q<2*n) :
    timeOf n a q < 2*n := by
  unfold timeOf
  split <;> omega

theorem phase_time (n a q : Nat) (ha : a<2*n) (hq : q<2*n) :
    phase n a (timeOf n a q)=q := by
  rw [phase_formula n a _ ha (time_lt n a q ha hq)]
  unfold timeOf
  split <;> split <;> omega

theorem phase_injective (n a t u : Nat) (ha : a<2*n) (ht : t<2*n)
    (hu : u<2*n) (he : phase n a t = phase n a u) : t=u := by
  rw [phase_formula n a t ha ht, phase_formula n a u ha hu] at he
  split at he <;> split at he <;> omega

theorem every_site_twice (n p i j : Nat) (hi : i<n) (hj : j<n) :
    ∃ t u : Nat, t<2*n ∧ u<2*n ∧ t≠u ∧
      ∀ v : Nat, v<2*n → (position n p i v=j ↔ v=t ∨ v=u) := by
  let a := start n p i
  have ha : a<2*n := start_lt n p i hi
  have hq : 2*n-1-j < 2*n := by omega
  let t := timeOf n a j
  let u := timeOf n a (2*n-1-j)
  have ht : t<2*n := time_lt n a j ha (by omega)
  have hu : u<2*n := time_lt n a _ ha hq
  have et : phase n a t=j := phase_time n a j ha (by omega)
  have eu : phase n a u=2*n-1-j := phase_time n a _ ha hq
  refine ⟨t,u,ht,hu,?_,?_⟩
  · intro e
    rw [e, eu] at et
    omega
  · intro v hv
    rw [position_phase _ _ _ _ hi, site_preimages n j _ hj (phase_lt n a v (by omega))]
    change (phase n a v = j ∨ phase n a v = 2*n-1-j) ↔ v=t ∨ v=u
    constructor
    · intro h
      rcases h with h|h
      · left
        exact phase_injective n a v t ha hv ht (h.trans et.symm)
      · right
        exact phase_injective n a v u ha hv hu (h.trans eu.symm)
    · intro h
      rcases h with h|h
      · left
        rw [h,et]
      · right
        rw [h,eu]

def sumZ (x : Nat → Int) : Nat → Int
  | 0 => 0
  | t+1 => sumZ x t + x t

theorem telescoping (x : Nat → Int) (m : Nat) :
    sumZ (fun k => x k + x (k+1)) m =
      2 * sumZ x m + x m - x 0 := by
  induction m with
  | zero => simp [sumZ]
  | succ m ih =>
    simp only [sumZ]
    rw [ih]
    omega

theorem mean_cycle_cleared (x : Nat → Int) (m : Nat) (h : x m=x 0) :
    sumZ (fun k => x k + x (k+1)) m = 2 * sumZ x m := by
  rw [telescoping, h]
  omega

#print axioms mean_cycle_cleared
#print axioms cycle_return
#print axioms every_site_twice
end ReflectingRoute
