import StabilizerCompression
namespace MajoranaAffine
noncomputable section
variable {A : Type*}

inductive PhasePath (E : A→A→Bool→Prop) : A→A→Bool→Prop
  | refl (a : A) : PhasePath E a a false
  | edge {a b : A} {p : Bool} : E a b p→PhasePath E a b p
  | symm {a b : A} {p : Bool} : PhasePath E a b p→PhasePath E b a p
  | trans {a b c : A} {p q : Bool} : PhasePath E a b p→PhasePath E b c q→PhasePath E a c (Bool.xor p q)

theorem path_has_phase (E : A→A→Bool→Prop) {a b : A}
    (h : EdgePath (fun a b=>∃p,E a b p) a b) : ∃p,PhasePath E a b p := by
  induction h with
  | refl a=> exact ⟨false,PhasePath.refl a⟩
  | edge he=> obtain ⟨p,hp⟩ := he; exact ⟨p,PhasePath.edge hp⟩
  | symm _ ih=> obtain ⟨p,hp⟩ := ih; exact ⟨p,PhasePath.symm hp⟩
  | trans _ _ ih1 ih2=> obtain ⟨p,hp⟩ := ih1; obtain ⟨q,hq⟩ := ih2; exact ⟨_,PhasePath.trans hp hq⟩

theorem potential_path_phase (E : A→A→Bool→Prop) (v : A→Bool)
    (h : ∀a b p,E a b p→cutPhase v a b=p) {a b : A} {p : Bool} (hp : PhasePath E a b p) :
    cutPhase v a b=p := by
  induction hp with
  | refl a=> cases ha:v a <;> simp [cutPhase,ha]
  | edge he=>exact h _ _ _ he
  | symm h0 ih=> rw [←ih];simp [cutPhase,Bool.xor_comm]
  | @trans a b c p q h1 h2 ih1 ih2=>
    rw [←ih1,←ih2]
    cases ha:v a <;> cases hb:v b <;> cases hc:v c <;> simp [cutPhase,ha,hb,hc]

theorem no_odd_cycle_of_potential (E : A→A→Bool→Prop) (v : A→Bool)
    (h : ∀a b p,E a b p→cutPhase v a b=p) : ∀a,¬PhasePath E a a true := by
  intro a ha
  have hh := potential_path_phase E v h ha
  cases hv:v a <;> simp [cutPhase,hv] at hh

theorem phase_path_unique (E : A→A→Bool→Prop) (h : ∀a,¬PhasePath E a a true)
    {a b : A} {p q : Bool} (hp : PhasePath E a b p) (hq : PhasePath E a b q) : p=q := by
  have hh := PhasePath.trans hp (PhasePath.symm hq)
  cases p <;> cases q <;> simp_all [h a] 

theorem potential_of_no_odd_cycle (E : A→A→Bool→Prop) (root : A)
    (hconn : ∀a b,EdgePath (fun a b=>∃p,E a b p) a b) (h : ∀a,¬PhasePath E a a true) :
    ∃v : A→Bool,∀a b p,E a b p→cutPhase v a b=p := by
  classical
  let v : A→Bool := fun a=>decide (PhasePath E root a true)
  have hv (a : A) : PhasePath E root a (v a) := by
    obtain ⟨p,hp⟩ := path_has_phase E (hconn root a)
    cases p with
    | true =>
      have he : v a=true := by simp [v,hp]
      rwa [he]
    | false =>
      have hn : ¬PhasePath E root a true := by
        intro ht; have hh := phase_path_unique E h hp ht; contradiction
      have he : v a=false := by simp [v,hn]
      rwa [he]
  refine ⟨v,?_⟩
  intro a b p hab
  have hh := phase_path_unique E h (PhasePath.trans (hv a) (PhasePath.edge hab)) (hv b)
  unfold cutPhase
  cases ha:v a <;> cases hb:v b <;> cases p <;> simp_all

theorem cut_consistency_iff (E : A→A→Bool→Prop) (root : A)
    (hconn : ∀a b,EdgePath (fun a b=>∃p,E a b p) a b) :
    (∃v : A→Bool,∀a b p,E a b p→cutPhase v a b=p) ↔ ∀a,¬PhasePath E a a true := by
  constructor
  · rintro ⟨v,hv⟩;exact no_odd_cycle_of_potential E v hv
  · exact potential_of_no_odd_cycle E root hconn

theorem potential_unique_up_to_complement (E : A→A→Bool→Prop) (root : A)
    (hconn : ∀a b,EdgePath (fun a b=>∃p,E a b p) a b) (v w : A→Bool)
    (hv : ∀a b p,E a b p→cutPhase v a b=p) (hw : ∀a b p,E a b p→cutPhase w a b=p) :
    w=v ∨ w=(fun a=>!v a) := by
  have hh (a : A) : cutPhase v root a=cutPhase w root a := by
    obtain ⟨p,hp⟩ := path_has_phase E (hconn root a)
    rw [potential_path_phase E v hv hp,potential_path_phase E w hw hp]
  by_cases hr : v root=w root
  · left
    funext a
    have he := hh a
    unfold cutPhase at he
    rw [hr] at he
    cases h1:w root <;> cases h2:v a <;> cases h3:w a <;> simp_all
  · right
    funext a
    have he := hh a
    unfold cutPhase at he
    cases h1:v root <;> cases h2:w root <;> cases h3:v a <;> cases h4:w a <;> simp_all

#print axioms path_has_phase
#print axioms potential_path_phase
#print axioms no_odd_cycle_of_potential
#print axioms phase_path_unique
#print axioms potential_of_no_odd_cycle
#print axioms cut_consistency_iff
#print axioms potential_unique_up_to_complement
end
end MajoranaAffine
