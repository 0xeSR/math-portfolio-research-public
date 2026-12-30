import Std
namespace K251Atomic
def C : Nat → Nat × Nat
 | 0 => (5,4)
 | 1 => (5,3)
 | 2 => (17,8)
 | 3 => (13,5)
 | _ => (503,128)
def obsSq (p q z : Nat) : Nat × Nat :=
  let (a,b) := C p
  let (c,d) := C q
  let (e,f) := C z
  ((e*b*d+f*a*c)^2, f^2*(a^2-b^2)*(c^2-d^2))
def eqObs (p q z n d : Nat) : Bool :=
  let (A,B) := obsSq p q z
  A*d == n*B
def triples : List (Nat × Nat × Nat) :=
  (List.range 5).flatMap fun p =>
    (List.range 5).flatMap fun q =>
      if p ≤ q then (List.range 5).map (fun z => (p,q,z)) else []
def findObs (n d : Nat) := triples.filter (fun (p,q,z) => eqObs p q z n d)
theorem all_triples : triples.length=75 := by decide
theorem reset : findObs 25 1 = [(0,0,0)] := by decide
theorem branch : findObs 78961 3600 = [(0,1,3),(0,2,4)] := by decide
theorem transit : findObs 543169 90000 = [(1,2,3)] := by decide
theorem terminal : findObs 21025 4096 = [(1,1,0)] := by decide
#print axioms all_triples
#print axioms reset
#print axioms branch
#print axioms transit
#print axioms terminal
end K251Atomic
