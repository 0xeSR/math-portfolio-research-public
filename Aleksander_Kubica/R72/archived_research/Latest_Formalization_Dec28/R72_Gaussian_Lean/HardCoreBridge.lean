import HardCore
import Coupling
set_option autoImplicit false
namespace R72HardCoreBridge
open R72HardCore R72Coupling

/-- Common denominator covers all potentially available suffix partitions. -/
def Common (a b D : Nat) : List Bool → Prop
| [] => True
| x::xs => Z a b (x::xs) 0 ∣ D ∧ Common a b D xs

def denProduct (a b : Nat) : List Bool → Nat
| [] => 1
| x::xs => Z a b (x::xs) 0 * denProduct a b xs

theorem denProduct_pos (a b : Nat) (hb : 0<b) (xs : List Bool) :
    0<denProduct a b xs := by
  induction xs with
  | nil => simp [denProduct]
  | cons x xs ih => exact Nat.mul_pos (Z_pos a b hb (x::xs) 0) ih

theorem common_mul (a b D c : Nat) (xs : List Bool) (h : Common a b D xs) :
    Common a b (D*c) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨Nat.dvd_trans h.1 (Nat.dvd_mul_right _ _),ih h.2⟩

theorem common_product (a b : Nat) (xs : List Bool) :
    Common a b (denProduct a b xs) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨Nat.dvd_mul_right _ _,?_⟩
    change Common a b (Z a b (x::xs) 0 * denProduct a b xs) xs
    simpa [Nat.mul_comm] using common_mul a b (denProduct a b xs)
      (Z a b (x::xs) 0) xs ih

def pnum (a b D : Nat) (xs : List Bool) : Nat :=
  (D / Z a b (true::xs) 0) * (a*Z a b xs 2)
def qnum (a b D : Nat) : Nat := (D/(a+b))*a
def enum (a b D : Nat) : Nat := (D/(b*b))*(2*a*a)
def knum (a b D : Nat) : Nat := (D/((a+b)*(a+b)))*(2*a*a)

theorem div_mult_exact (D s t : Nat) (hd : s∣D) :
    (D/s*t)*s = D*t := by
  have h := Nat.div_mul_cancel hd
  calc
    (D/s*t)*s = (D/s*s)*t := by ac_rfl
    _ = D*t := by rw[h]

theorem p_exact (a b D : Nat) (xs : List Bool) (h : Z a b (true::xs) 0∣D) :
    pnum a b D xs * Z a b (true::xs) 0 = D*(a*Z a b xs 2) :=
  div_mult_exact _ _ _ h

theorem q_exact (a b D : Nat) (h : a+b∣D) :
    qnum a b D*(a+b)=D*a := div_mult_exact _ _ _ h

theorem e_exact (a b D : Nat) (h : b*b∣D) :
    enum a b D*(b*b)=D*(2*a*a) := div_mult_exact _ _ _ h

theorem k_exact (a b D : Nat) (h : (a+b)*(a+b)∣D) :
    knum a b D*((a+b)*(a+b))=D*(2*a*a) := div_mult_exact _ _ _ h

theorem q_le (a b D : Nat) (hb : 0<b) (h : a+b∣D) :
    qnum a b D ≤ D := by
  have h1 := q_exact a b D h
  have h2 := Nat.mul_le_mul_left D (show a≤a+b by omega)
  have H : qnum a b D*(a+b) ≤ D*(a+b) := by rw[h1]; exact h2
  exact Nat.le_of_mul_le_mul_right H (by omega)

theorem p_le_q (a b D : Nat) (hb : 0<b) (xs : List Bool)
    (hp : Z a b (true::xs) 0 ∣ D) (hq : a+b∣D) :
    pnum a b D xs ≤ qnum a b D := by
  let X := Z a b (true::xs) 0
  let P := pnum a b D xs
  let Q := qnum a b D
  have H : (a+b)*(a*Z a b xs 2) ≤ a*X := conditional_upper a b xs
  have H' := Nat.mul_le_mul_left D H
  have hP : P*X=D*(a*Z a b xs 2) := p_exact a b D xs hp
  have hQ : Q*(a+b)=D*a := q_exact a b D hq
  have h1 : P*(X*(a+b)) ≤ Q*(X*(a+b)) := by
    calc
      P*(X*(a+b)) = (P*X)*(a+b) := by ac_rfl
      _ = D*((a+b)*(a*Z a b xs 2)) := by rw[hP]; ac_rfl
      _ ≤ D*(a*X) := H'
      _ = (Q*(a+b))*X := by rw[hQ]; ac_rfl
      _ = Q*(X*(a+b)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (Z_pos a b hb _ _) (by omega))

theorem p_diff (a b D : Nat) (hb : 0<b) (xs : List Bool)
    (hp : Z a b (true::xs) 0∣D) (hq : a+b∣D) (he : b*b∣D) :
    qnum a b D - pnum a b D xs ≤ enum a b D := by
  let X := Z a b (true::xs) 0
  let P := pnum a b D xs
  let Q := qnum a b D
  let E := enum a b D
  let L := b*b*(a+b)*X
  have hP : P*X=D*(a*Z a b xs 2) := p_exact a b D xs hp
  have hQ : Q*(a+b)=D*a := q_exact a b D hq
  have hE : E*(b*b)=D*(2*a*a) := e_exact a b D he
  have H := Nat.mul_le_mul_left D (conditional_second_order a b xs)
  have h1 : Q*L ≤ P*L+E*L := by
    calc
      Q*L = (Q*(a+b))*(b*b*X) := by unfold L; ac_rfl
      _ = D*(b*b*a*X) := by rw[hQ]; ac_rfl
      _ ≤ D*(b*b*(a+b)*(a*Z a b xs 2)+2*a*a*(a+b)*X) := H
      _ = (D*(a*Z a b xs 2))*(b*b*(a+b))+(D*(2*a*a))*((a+b)*X) := by
        simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      _ = P*L+E*L := by rw[←hP,←hE]; unfold L; congr 1 <;> ac_rfl
  have hL : 0<L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hb) (by omega)) (Z_pos a b hb _ _)
  have h2 : Q≤P+E := Nat.le_of_mul_le_mul_right (by simpa [Nat.add_mul] using h1) hL
  exact Nat.sub_le_iff_le_add.mpr (by omega)

theorem k_charge (a b D : Nat) (hb : 0<b) (hq : a+b∣D)
    (hk : (a+b)*(a+b)∣D) :
    2*qnum a b D*qnum a b D ≤ D*knum a b D := by
  let Q := qnum a b D
  let K := knum a b D
  let L := (a+b)*(a+b)
  have hQ : Q*(a+b)=D*a := q_exact a b D hq
  have hK : K*L=D*(2*a*a) := k_exact a b D hk
  have H : (2*Q*Q)*L=D*K*L := by
    calc
      (2*Q*Q)*L=2*(Q*(a+b))*(Q*(a+b)) := by unfold L; ac_rfl
      _=2*(D*a)*(D*a) := by rw[hQ]
      _=D*(D*(2*a*a)) := by ac_rfl
      _=D*K*L := by rw[←hK]; ac_rfl
  have hL : 0<L := Nat.mul_pos (by omega) (by omega)
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_eq H) hL

def chooseP (a b D : Nat) (ok : Bool) (xs : List Bool) (k : Nat) : Nat :=
  if ok && k==0 then pnum a b D xs else 0

/-- Construct the explicit four-branch maximal coupling tree by recursion. -/
def build (a b D : Nat) : (xs : List Bool) → Nat → Tree xs.length
| [],_ => .leaf
| ok::xs,k =>
  let p := chooseP a b D ok xs k
  let w := maximal D p (qnum a b D)
  .step w.1 w.2.1 w.2.2.1 w.2.2.2
    (build a b D xs (k-1)) (build a b D xs (k-1))
    (build a b D xs 2) (build a b D xs 2)

def ScheduleMatches (allowed : Nat → Bool) : List Bool → Prop
| [] => True
| ok::xs => allowed xs.length=ok ∧ ScheduleMatches allowed xs

def schedule : List Bool → Nat → Bool
| [],_ => false
| ok::xs,i => if i=xs.length then ok else schedule xs i

theorem schedule_agrees (xs : List Bool) (i : Nat) (h : i<xs.length)
    (ok : Bool) : schedule (ok::xs) i = schedule xs i := by
  simp [schedule,show i≠xs.length by omega]

theorem schedule_match_congr (a b : Nat→Bool) (xs : List Bool)
    (h : ∀ i, i<xs.length → a i=b i) (hm : ScheduleMatches a xs) :
    ScheduleMatches b xs := by
  induction xs with
  | nil => trivial
  | cons ok xs ih =>
    refine ⟨?_,?_⟩
    · exact (h xs.length (by simp)).symm.trans hm.1
    · exact ih (fun i hi => h i (by simp; omega)) hm.2

theorem schedule_matches (xs : List Bool) : ScheduleMatches (schedule xs) xs := by
  induction xs with
  | nil => trivial
  | cons ok xs ih =>
    refine ⟨by simp [schedule],?_⟩
    exact schedule_match_congr (schedule xs) (schedule (ok::xs)) xs
      (fun i hi => (schedule_agrees xs i hi ok).symm) ih

theorem build_hcValid (a b D : Nat) (hb : 0<b)
    (hq : a+b∣D) (he : b*b∣D) (xs : List Bool) (k : Nat)
    (allowed : Nat→Bool) (hm : ScheduleMatches allowed xs)
    (hC : Common a b D xs) :
    hcValid D (qnum a b D) (enum a b D) allowed (build a b D xs k) k := by
  induction xs generalizing k with
  | nil => trivial
  | cons ok xs ih =>
    simp only [build,hcValid]
    refine ⟨chooseP a b D ok xs k,rfl,rfl,rfl,rfl,?_,
      ih (k-1) hm.2 hC.2,ih (k-1) hm.2 hC.2,
      ih 2 hm.2 hC.2,ih 2 hm.2 hC.2⟩
    rw [hm.1]
    cases ok with
    | false => simp [chooseP]
    | true =>
      by_cases hk : k=0
      · simp [chooseP,hk]
        have H := p_diff a b D hb xs hC.1 hq he
        exact ⟨p_le_q a b D hb xs hC.1 hq,by omega⟩
      · simp [chooseP,hk]

def denominator (a b : Nat) (xs : List Bool) : Nat :=
  denProduct a b xs * (((a+b)*(a+b))*(b*b))

theorem denominator_pos (a b : Nat) (hb : 0<b) (xs : List Bool) :
    0<denominator a b xs := by
  exact Nat.mul_pos (denProduct_pos a b hb xs)
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos hb hb))

theorem denominator_common (a b : Nat) (xs : List Bool) :
    Common a b (denominator a b xs) xs :=
  common_mul _ _ _ _ _ (common_product a b xs)

theorem denominator_q (a b : Nat) (xs : List Bool) :
    a+b ∣ denominator a b xs := by
  refine ⟨denProduct a b xs*((a+b)*(b*b)),?_⟩
  unfold denominator
  ac_rfl

theorem denominator_k (a b : Nat) (xs : List Bool) :
    (a+b)*(a+b) ∣ denominator a b xs := by
  refine ⟨denProduct a b xs*(b*b),?_⟩
  unfold denominator
  ac_rfl

theorem denominator_e (a b : Nat) (xs : List Bool) :
    b*b ∣ denominator a b xs := by
  refine ⟨denProduct a b xs*((a+b)*(a+b)),?_⟩
  unfold denominator
  ac_rfl

/-- Fully instantiated finite hard-core coupling: integer rational weights a,b
and arbitrary externally prohibited positions. This proves the recursive
weighted construction's expected mismatch bound, with no abstract validity
hypothesis remaining. -/
theorem exact_hardcore_discrepancy (a b : Nat) (hb : 0<b) (xs : List Bool) :
    let D := denominator a b xs
    let q := qnum a b D
    let E := enum a b D
    let K := knum a b D
    let t := build a b D xs 0
    D*cost t ≤ budget (hcBudget q E K (schedule xs)) xs.length * D^xs.length := by
  dsimp only
  apply hc_cost
  · exact q_le a b _ hb (denominator_q a b xs)
  · exact k_charge a b _ hb (denominator_q a b xs) (denominator_k a b xs)
  · exact build_hcValid a b _ hb (denominator_q a b xs) (denominator_e a b xs)
      xs 0 (schedule xs) (schedule_matches xs) (denominator_common a b xs)

/-- Unnormalized weight of a specified actual occupation word; illegal
or wrong-length words have weight zero. -/
def wordWeight (a b : Nat) : List Bool → Nat → List Bool → Nat
| [],_,[] => 1
| [],_,_::_ => 0
| _::_,_,[] => 0
| ok::xs,k,v::vs =>
  if v then
    if ok && k==0 then a*wordWeight a b xs 2 vs else 0
  else b*wordWeight a b xs (k-1) vs

def firstMass {n : Nat} : Tree n → List Bool → Nat
| .leaf,[] => 1
| .leaf,_::_ => 0
| .step _ _ _ _ _ _ _ _,[] => 0
| .step a b c d t0 t1 t2 t3,v::vs =>
  if v then c*firstMass t2 vs+d*firstMass t3 vs
  else a*firstMass t0 vs+b*firstMass t1 vs

def secondMass {n : Nat} : Tree n → List Bool → Nat
| .leaf,[] => 1
| .leaf,_::_ => 0
| .step _ _ _ _ _ _ _ _,[] => 0
| .step a b c d t0 t1 t2 t3,v::vs =>
  if v then b*secondMass t1 vs+d*secondMass t3 vs
  else a*secondMass t0 vs+c*secondMass t2 vs

def binWeight (D q : Nat) : List Bool → Nat
| [] => 1
| v::vs => (if v then q else D-q)*binWeight D q vs

theorem maximal_zeroFirst (D p q : Nat) (hp : p≤D) (hq : q≤D) :
    (maximal D p q).1+(maximal D p q).2.1=D-p := by
  have h := maximal_mass D p q hp hq
  have h' := maximal_first D p q
  omega

theorem maximal_zeroSecond (D p q : Nat) (hp : p≤D) (hq : q≤D) :
    (maximal D p q).1+(maximal D p q).2.2.1=D-q := by
  have h := maximal_mass D p q hp hq
  have h' := maximal_second D p q
  omega

theorem choose_le (a b D : Nat) (hb : 0<b) (hq : a+b∣D)
    (ok : Bool) (xs : List Bool) (k : Nat) (hC : Common a b D (ok::xs)) :
    chooseP a b D ok xs k ≤ qnum a b D := by
  cases ok with
  | false => simp [chooseP]
  | true =>
    by_cases hk : k=0
    · simpa [chooseP,hk] using p_le_q a b D hb xs hC.1 hq
    · simp [chooseP,hk]

/-- The actual-coordinate marginal is precisely the weighted hard-core law.
Cross multiplication avoids division and covers every occupation word,
including forbidden words and mismatched lengths. -/
theorem first_marginal_exact (a b D : Nat) (hb : 0<b) (hq : a+b∣D)
    (xs : List Bool) (k : Nat) (hC : Common a b D xs) (vs : List Bool) :
    Z a b xs k * firstMass (build a b D xs k) vs =
      D^xs.length * wordWeight a b xs k vs := by
  induction xs generalizing k vs with
  | nil => cases vs <;> simp [Z,build,firstMass,wordWeight]
  | cons ok xs ih =>
    cases vs with
    | nil => simp [build,firstMass,wordWeight]
    | cons v vs =>
      let p := chooseP a b D ok xs k
      let q := qnum a b D
      have hp : p≤q := choose_le a b D hb hq ok xs k hC
      have hq' : q≤D := q_le a b D hb hq
      have hpD : p≤D := Nat.le_trans hp hq'
      have step1 : firstMass (build a b D (ok::xs) k) (v::vs) =
        if v then p*firstMass (build a b D xs 2) vs
        else (D-p)*firstMass (build a b D xs (k-1)) vs := by
        cases v with
        | false =>
          simp only [build,firstMass,Bool.false_eq_true,↓reduceIte,←Nat.add_mul]
          rw [maximal_zeroFirst D p q hpD hq']
        | true =>
          simp only [build,firstMass,↓reduceIte,←Nat.add_mul]
          rw [maximal_first]
      rw[step1]
      cases v with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,wordWeight,List.length_cons,Nat.pow_succ]
        have H := ih (k-1) hC.2 vs
        have hz : p*Z a b (ok::xs) k =
            D*(if ok && k==0 then a*Z a b xs 2 else 0) := by
          cases ok with
          | false => simp [p,chooseP]
          | true =>
            by_cases hk : k=0
            · subst k
              simpa [p,chooseP] using p_exact a b D xs hC.1
            · simp [p,chooseP,hk]
        have hZ : Z a b (ok::xs) k =
            b*Z a b xs (k-1)+(if ok && k==0 then a*Z a b xs 2 else 0) := rfl
        have hz0 : Z a b (ok::xs) k*(D-p)=D*(b*Z a b xs (k-1)) := by
          have hh := Nat.mul_le_mul_right (Z a b (ok::xs) k) hpD
          have hh' := Nat.sub_add_cancel hh
          rw [←Nat.sub_mul,hz] at hh'
          have hsum : (D-p)*Z a b (ok::xs) k + D*(if ok && k==0 then a*Z a b xs 2 else 0) =
              D*(b*Z a b xs (k-1))+D*(if ok && k==0 then a*Z a b xs 2 else 0) := by
            calc
              _ = D*Z a b (ok::xs) k := hh'
              _ = _ := by rw[hZ,Nat.mul_add]
          have H1 := Nat.add_right_cancel hsum
          simpa [Nat.mul_comm] using H1
        calc
          Z a b (ok::xs) k*((D-p)*firstMass (build a b D xs (k-1)) vs) =
            (Z a b (ok::xs) k*(D-p))*firstMass (build a b D xs (k-1)) vs := by ac_rfl
          _ = D*(b*Z a b xs (k-1))*firstMass (build a b D xs (k-1)) vs := by rw[hz0]
          _ = (D*b)*(Z a b xs (k-1)*firstMass (build a b D xs (k-1)) vs) := by ac_rfl
          _ = D^xs.length*D*(b*wordWeight a b xs (k-1) vs) := by rw[H]; ac_rfl
      | true =>
        simp only [↓reduceIte,wordWeight,List.length_cons,Nat.pow_succ]
        have H := ih 2 hC.2 vs
        cases ok with
        | false => simp [p,chooseP]
        | true =>
          by_cases hk : k=0
          · subst k
            have hP : p*Z a b (true::xs) 0 = D*(a*Z a b xs 2) := by
              simpa [p,chooseP] using p_exact a b D xs hC.1
            simp only [Bool.and_true,beq_self_eq_true,↓reduceIte]
            calc
              Z a b (true::xs) 0*(p*firstMass (build a b D xs 2) vs) =
                (p*Z a b (true::xs) 0)*firstMass (build a b D xs 2) vs := by ac_rfl
              _ = D*(a*Z a b xs 2)*firstMass (build a b D xs 2) vs := by rw[hP]
              _ = (D*a)*(Z a b xs 2*firstMass (build a b D xs 2) vs) := by ac_rfl
              _ = D^xs.length*D*(a*wordWeight a b xs 2 vs) := by rw[H]; ac_rfl
          · simp [p,chooseP,hk]

/-- The comparison-coordinate marginal is exactly iid Bernoulli q/D. -/
theorem second_marginal_exact (a b D : Nat) (hb : 0<b) (hq : a+b∣D)
    (xs : List Bool) (k : Nat) (hC : Common a b D xs) (vs : List Bool)
    (hL : vs.length=xs.length) :
    secondMass (build a b D xs k) vs = binWeight D (qnum a b D) vs := by
  induction xs generalizing k vs with
  | nil => cases vs <;> simp_all [build,secondMass,binWeight]
  | cons ok xs ih =>
    cases vs with
    | nil => simp at hL
    | cons v vs =>
      have hl : vs.length=xs.length := by simpa using hL
      let p := chooseP a b D ok xs k
      let q := qnum a b D
      have hp : p≤q := choose_le a b D hb hq ok xs k hC
      have hq' : q≤D := q_le a b D hb hq
      have hpD : p≤D := Nat.le_trans hp hq'
      cases v with
      | false =>
        simp only [build,secondMass,Bool.false_eq_true,↓reduceIte,binWeight,
          ih (k-1) hC.2 vs hl,ih 2 hC.2 vs hl,←Nat.add_mul]
        rw [maximal_zeroSecond D p q hpD hq']
      | true =>
        simp only [build,secondMass,↓reduceIte,binWeight,
          ih (k-1) hC.2 vs hl,ih 2 hC.2 vs hl,←Nat.add_mul]
        rw [maximal_second]

def forbidden : List Bool → Nat
| [] => 0
| x::xs => (if x then 0 else 1)+forbidden xs

theorem budget_congr (f g : Nat→Nat) (n : Nat)
    (h : ∀ i, i<n → f i=g i) : budget f n=budget g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [budget]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem explicit_budget (q E K : Nat) (allowed : Nat→Bool) (xs : List Bool)
    (h : ScheduleMatches allowed xs) :
    budget (hcBudget q E K allowed) xs.length = (E+K)*xs.length+q*forbidden xs := by
  induction xs with
  | nil => simp [budget,forbidden]
  | cons ok xs ih =>
    simp only [List.length_cons,budget]
    rw [ih h.2]
    unfold hcBudget
    rw [h.1]
    cases ok <;> simp [forbidden,Nat.mul_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Integrated exact finite-law certificate: the explicit weighted tree
has the two required marginals, total mass D^N and the expected mismatch
budget N(E+K)+q times the count of externally forbidden sites. -/
theorem complete_finite_coupling (a b : Nat) (hb : 0<b) (xs : List Bool) :
    let D := denominator a b xs
    let q := qnum a b D
    let E := enum a b D
    let K := knum a b D
    let t := build a b D xs 0
    0<D ∧ q*(a+b)=D*a ∧ E*(b*b)=D*(2*a*a) ∧
      K*((a+b)*(a+b))=D*(2*a*a) ∧ mass t=D^xs.length ∧
      (∀ vs, Z a b xs 0*firstMass t vs=D^xs.length*wordWeight a b xs 0 vs) ∧
      (∀ vs : List Bool, vs.length=xs.length → secondMass t vs=binWeight D q vs) ∧
      D*cost t ≤ ((E+K)*xs.length+q*forbidden xs)*D^xs.length := by
  dsimp only
  let D := denominator a b xs
  have hD := denominator_pos a b hb xs
  have hq := denominator_q a b xs
  have hE := denominator_e a b xs
  have hK := denominator_k a b xs
  have hC := denominator_common a b xs
  have hv := build_hcValid a b D hb hq hE xs 0
    (schedule xs) (schedule_matches xs) hC
  have hp := hc_potential D (qnum a b D) (enum a b D) (knum a b D)
    (schedule xs) (q_le a b D hb hq) (k_charge a b D hb hq hK)
    (build a b D xs 0) 0 hv
  refine ⟨hD,q_exact a b D hq,e_exact a b D hE,k_exact a b D hK,
    potential_mass D _ _ _ hp,
    first_marginal_exact a b D hb hq xs 0 hC,
    second_marginal_exact a b D hb hq xs 0 hC,?_⟩
  have H := exact_hardcore_discrepancy a b hb xs
  dsimp only at H
  rw [explicit_budget _ _ _ _ xs (schedule_matches xs)] at H
  exact H

end R72HardCoreBridge
