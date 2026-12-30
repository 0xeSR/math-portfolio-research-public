import Std
set_option autoImplicit false
namespace R72Coupling

/-- All finite adapted binary coupling histories. The two off-diagonal
branches represent a mismatch. Every row uses common integer denominator D. -/
inductive Tree : Nat → Type where
| leaf : Tree 0
| step {n : Nat} (w00 w01 w10 w11 : Nat)
    (t00 t01 t10 t11 : Tree n) : Tree (n+1)

def weighted (w00 w01 w10 w11 v00 v01 v10 v11 : Nat) : Nat :=
  w00*v00+w01*v01+w10*v10+w11*v11

def mass {n : Nat} : Tree n → Nat
| .leaf => 1
| .step a b c d t0 t1 t2 t3 =>
  weighted a b c d (mass t0) (mass t1) (mass t2) (mass t3)

/-- Unnormalized sum of the number of mismatches over the weighted histories. -/
def cost {n : Nat} : Tree n → Nat
| .leaf => 0
| .step a b c d t0 t1 t2 t3 =>
  weighted a b c d (cost t0) (cost t1+mass t1) (cost t2+mass t2) (cost t3)

/-- Each node may use history-dependent weights and descendants.
The mismatch budget may depend on the remaining layer number. -/
def valid (D : Nat) (eps : Nat → Nat) {n : Nat} : Tree n → Prop
| .leaf => True
| .step (n:=n) a b c d t0 t1 t2 t3 =>
  a+b+c+d=D ∧ b+c≤eps n ∧
  valid D eps t0 ∧ valid D eps t1 ∧ valid D eps t2 ∧ valid D eps t3

def budget (eps : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => budget eps n + eps n

theorem weighted_mul (a b c d x : Nat) :
    weighted a b c d x x x x = (a+b+c+d)*x := by
  simp [weighted,Nat.add_mul]

theorem weighted_mono (a b c d x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (h0 : x0≤y0) (h1 : x1≤y1) (h2 : x2≤y2) (h3 : x3≤y3) :
    weighted a b c d x0 x1 x2 x3 ≤ weighted a b c d y0 y1 y2 y3 := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left a h0) (Nat.mul_le_mul_left b h1))
    (Nat.mul_le_mul_left c h2)) (Nat.mul_le_mul_left d h3)

theorem mass_exact (D : Nat) (eps : Nat → Nat) {n : Nat} (t : Tree n)
    (h : valid D eps t) : mass t = D^n := by
  induction t with
  | leaf => rfl
  | @step n a b c d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    rcases h with ⟨hw,_,h0,h1,h2,h3⟩
    simp [mass,ih0 h0,ih1 h1,ih2 h2,ih3 h3,weighted_mul,hw,Nat.pow_succ,Nat.mul_comm]

/-- Rigorous adapted-coupling expected Hamming discrepancy bound:
D*cost ≤ total local budget * D^n.
No independence of the conditional weights is required. -/
theorem cost_bound (D : Nat) (eps : Nat → Nat) {n : Nat} (t : Tree n)
    (h : valid D eps t) : D * cost t ≤ budget eps n * D^n := by
  induction t with
  | leaf => simp [cost,budget]
  | @step n a b c d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    rcases h with ⟨hw,he,h0,h1,h2,h3⟩
    have m1 := mass_exact D eps t1 h1
    have m2 := mass_exact D eps t2 h2
    have W := weighted_mono a b c d
      (D*cost t0) (D*cost t1) (D*cost t2) (D*cost t3)
      (budget eps n*D^n) (budget eps n*D^n) (budget eps n*D^n) (budget eps n*D^n)
      (ih0 h0) (ih1 h1) (ih2 h2) (ih3 h3)
    have W' : weighted a b c d (D*cost t0) (D*cost t1) (D*cost t2) (D*cost t3)
       ≤ D*(budget eps n*D^n) := by
      simpa [weighted_mul,hw] using W
    have E := Nat.mul_le_mul_right (D*D^n) he
    have S := Nat.add_le_add W' E
    calc
      D * cost (.step a b c d t0 t1 t2 t3) =
          weighted a b c d (D*cost t0) (D*cost t1) (D*cost t2) (D*cost t3)
           +(b+c)*(D*D^n) := by
        simp [cost,weighted,m1,m2,Nat.mul_add,Nat.add_mul,
          Nat.mul_left_comm,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      _ ≤ D*(budget eps n*D^n)+eps n*(D*D^n) := S
      _ = budget eps (n+1)*D^(n+1) := by
        simp [budget,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- Exact maximal coupling of Bernoulli variables with common denominator D.
The four masses (00,01,10,11) are (D-max(p,q),q-p,p-q,min(p,q)). -/
def maximal (D p q : Nat) : Nat × Nat × Nat × Nat :=
  (D-max p q,q-p,p-q,min p q)

theorem maximal_mass (D p q : Nat) (hp : p≤D) (hq : q≤D) :
    (maximal D p q).1+(maximal D p q).2.1+
      (maximal D p q).2.2.1+(maximal D p q).2.2.2=D := by
  simp [maximal]
  omega

theorem maximal_first (D p q : Nat) :
    (maximal D p q).2.2.1+(maximal D p q).2.2.2=p := by
  simp [maximal]

theorem maximal_second (D p q : Nat) :
    (maximal D p q).2.1+(maximal D p q).2.2.2=q := by
  simp [maximal]
  omega

theorem maximal_mismatch (D p q : Nat) :
    (maximal D p q).2.1+(maximal D p q).2.2.1=max p q-min p q := by
  simp [maximal]
  omega

/-- A predictable potential certifies a nonuniform local discrepancy budget.
At a step, the expected next potential plus mismatch charge is bounded
by the current potential plus deterministic budget. -/
def potentialValid (D : Nat) (eps : Nat → Nat) {n : Nat} : Tree n → Nat → Prop
| .leaf, _ => True
| .step (n:=n) a b c d t0 t1 t2 t3, phi =>
  a+b+c+d=D ∧ ∃ p0 p1 p2 p3,
    D*(b+c)+weighted a b c d p0 p1 p2 p3 ≤ D*(eps n+phi) ∧
    potentialValid D eps t0 p0 ∧ potentialValid D eps t1 p1 ∧
    potentialValid D eps t2 p2 ∧ potentialValid D eps t3 p3

theorem potential_mass (D : Nat) (eps : Nat → Nat) {n : Nat} (t : Tree n)
    (phi : Nat) (h : potentialValid D eps t phi) : mass t = D^n := by
  induction t generalizing phi with
  | leaf => rfl
  | @step n a b c d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    rcases h with ⟨hw,p0,p1,p2,p3,_,h0,h1,h2,h3⟩
    simp [mass,ih0 p0 h0,ih1 p1 h1,ih2 p2 h2,ih3 p3 h3,
      weighted_mul,hw,Nat.pow_succ,Nat.mul_comm]

theorem weighted_distribute (a b c d x y0 y1 y2 y3 k : Nat) :
    weighted a b c d ((x+y0)*k) ((x+y1)*k) ((x+y2)*k) ((x+y3)*k)
      = ((a+b+c+d)*x+weighted a b c d y0 y1 y2 y3)*k := by
  simp [weighted,Nat.mul_add,Nat.mul_left_comm,
    Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- Exact arbitrary-adaptation expected discrepancy via potential charging.
This permits a cooldown exclusion probability to be charged to earlier
occupied sites rather than counted pessimistically at every layer. -/
theorem potential_cost (D : Nat) (eps : Nat → Nat) {n : Nat} (t : Tree n)
    (phi : Nat) (h : potentialValid D eps t phi) :
    D*cost t ≤ (budget eps n+phi)*D^n := by
  induction t generalizing phi with
  | leaf => simp [cost,budget]
  | @step n a b c d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    rcases h with ⟨hw,p0,p1,p2,p3,hp,h0,h1,h2,h3⟩
    have m1 := potential_mass D eps t1 p1 h1
    have m2 := potential_mass D eps t2 p2 h2
    have W := weighted_mono a b c d
      (D*cost t0) (D*cost t1) (D*cost t2) (D*cost t3)
      ((budget eps n+p0)*D^n) ((budget eps n+p1)*D^n)
      ((budget eps n+p2)*D^n) ((budget eps n+p3)*D^n)
      (ih0 p0 h0) (ih1 p1 h1) (ih2 p2 h2) (ih3 p3 h3)
    rw [weighted_distribute,hw] at W
    have H := Nat.mul_le_mul_right (D^n) (Nat.add_le_add_left hp (D*budget eps n))
    calc
      D*cost (.step a b c d t0 t1 t2 t3) =
          weighted a b c d (D*cost t0) (D*cost t1) (D*cost t2) (D*cost t3)
          +(b+c)*(D*D^n) := by
        simp [cost,weighted,m1,m2,Nat.mul_add,Nat.add_mul,Nat.mul_left_comm,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      _ ≤ (D*budget eps n+weighted a b c d p0 p1 p2 p3)*D^n+(b+c)*(D*D^n) :=
        Nat.add_le_add_right W _
      _ ≤ (D*budget eps n+D*(eps n+phi))*D^n := by
        simpa [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H
      _ = (budget eps (n+1)+phi)*D^(n+1) := by
        simp [budget,Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,
          Nat.add_assoc]

/-- At an open site, conditional occupancy p≤q and mismatch ≤E.
A realized occupancy creates cooldown potential 2q. The charge is
at most E+K whenever 2q²≤D K. -/
theorem open_charge (D q E K a b c d : Nat)
    (ho : c+d≤q) (hm : b+c≤E) (hk : 2*q*q≤D*K) :
    D*(b+c)+weighted a b c d 0 0 (2*q) (2*q) ≤ D*(E+K) := by
  have h1 := Nat.mul_le_mul_left D hm
  have h2 := Nat.mul_le_mul_right (2*q) ho
  have h3 : weighted a b c d 0 0 (2*q) (2*q) ≤ D*K := by
    have h4 : (c+d)*(2*q) ≤ D*K := Nat.le_trans h2 (by
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hk)
    simpa [weighted,Nat.add_mul] using h4
  simpa [Nat.mul_add] using Nat.add_le_add h1 h3

/-- At a cooldown-blocked site, p=0, the other Bernoulli has mass q,
and the current potential q*(c+1) pays the whole mismatch q.
This identity is exact for either blocked cooldown level. -/
theorem blocked_charge (D q c : Nat) (hq : q≤D) :
    D*q+weighted (D-q) q 0 0 (q*c) (q*c) 0 0 = D*(q*(c+1)) := by
  have h : q+(D-q)=D := (Nat.add_comm q (D-q)).trans (Nat.sub_add_cancel hq)
  simp [weighted,←Nat.add_mul,h,Nat.mul_add,Nat.add_comm]

/-- The finite hard-core coupling model: at an available zero-cooldown
site the conditional inclusion p may be adapted, but obeys
0≤q-p≤E. At any blocked site p=0. The second coordinate has the fixed
independent Bernoulli marginal q/D. -/
def hcValid (D q E : Nat) (allowed : Nat → Bool) {n : Nat} : Tree n → Nat → Prop
| .leaf,_ => True
| .step (n:=n) a b c d t0 t1 t2 t3,k =>
  ∃ p, a=(maximal D p q).1 ∧ b=(maximal D p q).2.1 ∧
    c=(maximal D p q).2.2.1 ∧ d=(maximal D p q).2.2.2 ∧
    (if allowed n && k==0 then p≤q ∧ q-p≤E else p=0) ∧
    hcValid D q E allowed t0 (k-1) ∧ hcValid D q E allowed t1 (k-1) ∧
    hcValid D q E allowed t2 2 ∧ hcValid D q E allowed t3 2

def hcBudget (q E K : Nat) (allowed : Nat → Bool) (n : Nat) : Nat :=
  E+K+(if allowed n then 0 else q)

theorem hc_potential (D q E K : Nat) (allowed : Nat → Bool)
    (hq : q≤D) (hK : 2*q*q≤D*K) {n : Nat} (t : Tree n) (k : Nat)
    (h : hcValid D q E allowed t k) :
    potentialValid D (hcBudget q E K allowed) t (q*k) := by
  induction t generalizing k with
  | leaf => trivial
  | @step n a b c d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    rcases h with ⟨p,ha,hb,hc,hd,hp,h0,h1,h2,h3⟩
    subst a b c d
    have hpq : p≤q := by
      split at hp
      · exact hp.1
      · omega
    refine ⟨maximal_mass D p q (by omega) hq,
      q*(k-1),q*(k-1),q*2,q*2,?_,ih0 _ h0,ih1 _ h1,ih2 _ h2,ih3 _ h3⟩
    by_cases hav : allowed n = true
    · by_cases hk : k=0
      · have hm : q-p≤E := by
          have H : p≤q ∧ q-p≤E := by simpa [hav,hk] using hp
          exact H.2
        have H := open_charge D q E K
          (maximal D p q).1 (maximal D p q).2.1
          (maximal D p q).2.2.1 (maximal D p q).2.2.2
          (by rw [maximal_first]; exact hpq)
          (by rw [maximal_mismatch]; simpa [Nat.max_eq_right hpq,Nat.min_eq_left hpq] using hm)
          hK
        simpa [hav,hk,hcBudget,Nat.mul_comm] using H
      · have hz : p=0 := by simpa [hav,hk] using hp
        subst p
        have hk' : k-1+1=k := by omega
        have H := blocked_charge D q (k-1) hq
        simp [hk'] at H
        have HC : D*(q*k) ≤ D*(E+K+q*k) := Nat.mul_le_mul_left D (by omega)
        have HH := Nat.le_trans (Nat.le_of_eq H) HC
        simpa [maximal,hcBudget,hav,weighted,Nat.mul_comm] using HH
    · have hz : p=0 := by simpa [hav] using hp
      subst p
      have H := blocked_charge D q (k-1) hq
      have HC : D*(q*(k-1+1)) ≤ D*(E+K+q+q*k) := by
        have hk' : k-1+1≤k+1 := by omega
        have H1 := Nat.mul_le_mul_left q hk'
        apply Nat.mul_le_mul_left
        simp only [Nat.mul_add,Nat.mul_one] at H1 ⊢
        omega
      have HH := Nat.le_trans (Nat.le_of_eq H) HC
      simpa [maximal,hcBudget,hav,weighted,Nat.mul_comm] using HH

/-- Complete finite scalar hard-core/binary iid discrepancy estimate under
the exact conditional probability inequalities. Initial cooldown is zero.
D is a common integer denominator; E/D is uniform open-site error;
K/D pays at most 2(q/D)^2; externally blocked sites cost q/D. -/
theorem hc_cost (D q E K : Nat) (allowed : Nat → Bool)
    (hq : q≤D) (hK : 2*q*q≤D*K) {n : Nat} (t : Tree n)
    (h : hcValid D q E allowed t 0) :
    D*cost t ≤ budget (hcBudget q E K allowed) n * D^n := by
  have H := potential_cost D (hcBudget q E K allowed) t (q*0)
    (hc_potential D q E K allowed hq hK t 0 h)
  simpa using H

end R72Coupling
