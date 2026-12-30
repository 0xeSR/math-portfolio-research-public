import Std
set_option warningAsError true
namespace R192CommonEnergy
/-- Finite weighted probability numerator, with nonnegative integer weights.
    Rational product probabilities are represented by scale to a common denominator. -/
def mass {A:Type} (as:List A)(w:A→Nat)(p:A→Bool):Nat :=
  match as with
  | []=>0
  | a::as=> (if p a then w a else 0)+mass as w p

def count {H:Type}(hs:List H)(p:H→Bool):Nat :=
  match hs with
  | []=>0
  | h::hs=>(if p h then 1 else 0)+count hs p

def total {H:Type}(hs:List H)(f:H→Nat):Nat :=
  match hs with
  | []=>0
  | h::hs=>f h+total hs f

def any {H:Type}(hs:List H)(p:H→Bool):Bool :=
  match hs with
  | []=>false
  | h::hs=>p h || any hs p

theorem mass_union_two {A:Type}(as:List A)(w:A→Nat)(p q:A→Bool):
  mass as w (fun a=>p a || q a)≤mass as w p+mass as w q := by
  induction as with
  | nil=>simp[mass]
  | cons a as ih=>
    simp only[mass]
    by_cases h:p a=true <;> by_cases hq:q a=true <;> simp [h,hq] <;> omega

theorem union_mass {A H:Type}(as:List A)(w:A→Nat)(hs:List H)(p:H→A→Bool):
  mass as w (fun a=>any hs (fun h=>p h a))≤total hs (fun h=>mass as w (p h)) := by
  induction hs with
  | nil=>induction as with
         | nil=>simp[mass,total]
         | cons a as ih=>simp[mass,any,total] at *;exact ih
  | cons h hs ih=>
    simp only[any,total]
    have hh:=mass_union_two as w (p h) (fun a=>any hs (fun g=>p g a))
    omega

theorem total_add {H:Type}(hs:List H)(f g:H→Nat):
  total hs (fun h=>f h+g h)=total hs f+total hs g := by
  induction hs with
  | nil=>simp[total]
  | cons h hs ih=>simp[total,ih];omega

theorem total_indicators {A H:Type}(hs:List H)(w:A→Nat)(a:A)(p:H→A→Bool):
  total hs (fun h=>if p h a then w a else 0)=w a*count hs (fun h=>p h a) := by
  induction hs with
  | nil=>simp[total,count]
  | cons h hs ih=>
    simp only[total,count,ih]
    by_cases hp:p h a=true <;> simp [hp,Nat.mul_add] <;> omega

theorem sum_history_masses {A H:Type}(as:List A)(w:A→Nat)(hs:List H)(p:H→A→Bool):
  total hs (fun h=>mass as w (p h))=total as (fun a=>w a*count hs (fun h=>p h a)) := by
  induction as with
  | nil=>simp only[total,mass]
         induction hs with
         | nil=>rfl
         | cons h hs ih=>simp[total,ih]
  | cons a as ih=>
    simp only[mass,total]
    rw[total_add,total_indicators,ih]

theorem total_mul {H:Type}(hs:List H)(d:Nat)(f:H→Nat):
  total hs (fun h=>d*f h)=d*total hs f :=by
  induction hs with
  | nil=>simp[total]
  | cons h hs ih=>simp[total,ih,Nat.mul_add]

theorem total_mono {H:Type}(hs:List H)(f g:H→Nat)(h:∀x∈hs,f x≤g x):
  total hs f≤total hs g := by
  induction hs with
  | nil=>simp[total]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp[hy]))
    simp[total];omega

theorem weighted_count_cap {A H:Type}(as:List A)(w:A→Nat)(hs:List H)(p:H→A→Bool)(T:Nat)
    (hcap:∀a∈as,count hs (fun h=>p h a)≤T):
    total hs (fun h=>mass as w (p h))≤T*total as w :=by
  rw[sum_history_masses]
  have h:=total_mono as (fun a=>w a*count hs (fun h=>p h a)) (fun a=>T*w a) (by
    intro a ha
    have hh:=Nat.mul_le_mul_left (w a) (hcap a ha)
    simpa [Nat.mul_comm] using hh)
  rwa[total_mul] at h

/-- Exact one-energy-history union bound: overlapping cylinder occurrences
    pose no problem. If every possible history has a failure-mass fraction
    at most n/d, and every assignment occurs in at most T histories, then
    global union failure has fraction at most n*T/d. -/
theorem common_energy_union {A H:Type}(as:List A)(w:A→Nat)(hs:List H)
    (occ fail:H→A→Bool)(n d T:Nat)
    (hcap:∀a∈as,count hs (fun h=>occ h a)≤T)
    (hprob:∀h∈hs,d*mass as w (fail h)≤n*mass as w (occ h)):
    d*mass as w (fun a=>any hs (fun h=>fail h a))≤n*T*total as w :=by
  have hu:=Nat.mul_le_mul_left d (union_mass as w hs fail)
  have hs' :=total_mono hs (fun h=>d*mass as w (fail h)) (fun h=>n*mass as w (occ h)) hprob
  rw[total_mul,total_mul] at hs'
  have hc:=Nat.mul_le_mul_left n (weighted_count_cap as w hs occ T hcap)
  have he:n*(T*total as w)=n*T*total as w :=by simp[Nat.mul_assoc]
  omega

#print axioms mass_union_two
#print axioms union_mass
#print axioms sum_history_masses
#print axioms weighted_count_cap
#print axioms common_energy_union
end R192CommonEnergy
