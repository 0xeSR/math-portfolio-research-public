import Std
namespace R195IntervalCertificate
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
def prodCapExcept (k : Nat) : Nat :=
  (List.range 101).foldl (fun a i => if i=k then a else a*(8+3*i)) 1
def denCap : Nat :=
  15*fact 100*((List.range 101).foldl (fun a i => a*(8+3*i)) 1)
def numCap : Int :=
  8*((List.range 101).foldl (fun a k =>
    a+(-2:Int)^k * (3:Int)^(8+2*k) *
      (Int.ofNat (fact 100/fact k)) * Int.ofNat (prodCapExcept k)) 0)
def exp18Den : Nat :=
  (List.range 60).foldl (fun a k => a+18^k*(fact 59/fact k)) 0
def numTail : Nat := 1086*fact 59
def denTail : Nat := 5*exp18Den
def exp149Den : Nat := 1551*100^16*fact 16
def exp149Num : Nat :=
  1551*((List.range 16).foldl (fun a k =>
    a+149^k*100^(16-k)*(fact 16/fact k)) 0)+1700*149^16
theorem sqrt2pi_rational_bound : 44*100^2 < (251:Nat)^2*7 := by decide
theorem five_power_rational_bound : (1118:Nat)^2 < 5^3*100^2 := by decide
theorem exp149_rational_bound : 500*exp149Num < 2219*exp149Den := by decide
theorem path_decay_factor : (2219:Nat)*251 < 500*1118 := by decide
theorem cap_den_pos : 0 < denCap := by decide
theorem tail_den_pos : 0 < denTail := by decide
theorem cap_and_tail_certificate :
    (1000000:Int)*(numCap * Int.ofNat denTail + Int.ofNat (numTail*denCap)) <
      Int.ofNat (788623*denCap*denTail) := by decide
theorem one_step_mgf_bound : (4:Nat)*4<6*3 := by decide
#print axioms sqrt2pi_rational_bound
#print axioms five_power_rational_bound
#print axioms exp149_rational_bound
#print axioms path_decay_factor
#print axioms cap_den_pos
#print axioms tail_den_pos
#print axioms cap_and_tail_certificate
#print axioms one_step_mgf_bound
end R195IntervalCertificate
