import Witness
import Mathlib.Tactic.NoncommRing
namespace ThermalWitness

theorem even_Y_mediator_identity {R : Type*} [Ring R] (A B : R)
    (ha : A*A=1) (hb : B*B=1) (hc : B*A=A*B) :
    2-(A-B)*(A-B)=2*(A*B) := by
  calc
    _ = 2-A*A+A*B+B*A-B*B := by noncomm_ring
    _ = _ := by rw [ha,hb,hc];norm_num [two_mul];abel

theorem opposite_Y_mediator_identity {R : Type*} [Ring R] (A B : R)
    (ha : A*A=1) (hb : B*B=1) (hc : B*A=A*B) :
    2-(A+B)*(A+B)=-(2*(A*B)) := by
  calc
    _ = 2-A*A-A*B-B*A-B*B := by noncomm_ring
    _ = _ := by rw [ha,hb,hc];norm_num [two_mul];abel

theorem flags_penalty_dominates (E J L h b s : ℝ) (hs : 0≤s)
    (hL : 0≤L) (hb : h*s≤b) (hm : 2*J≤L*h) : E≤E-2*J*s+L*b := by
  have h1 := mul_le_mul_of_nonneg_right hm hs
  have h2 := mul_le_mul_of_nonneg_left hb hL
  nlinarith

theorem extensive_promise_gap (a b a' b' δ m : ℝ)
    (hgap : δ*m≤b-a) (ha : a'≤a+δ*m/4) (hb : b-δ*m/4≤b') :
    δ*m/2≤b'-a' := by linarith

#print axioms even_Y_mediator_identity
#print axioms opposite_Y_mediator_identity
#print axioms flags_penalty_dominates
#print axioms extensive_promise_gap
end ThermalWitness
