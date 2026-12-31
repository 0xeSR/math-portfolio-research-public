import Std
namespace K251Resolving
def C : Nat → Nat × Nat
 | 0 => (5,4)
 | 1 => (5,3)
 | 2 => (17,8)
 | 3 => (13,5)
 | 4 => (37,12)
 | _ => (2573,120)
def obsSq (p q z : Nat) : Nat × Nat :=
 let (a,b) := C p
 let (c,d) := C q
 let (e,f) := C z
 ((e*b*d+f*a*c)^2, f^2*(a^2-b^2)*(c^2-d^2))
def eqRat (a b : Nat × Nat) : Bool := a.1*b.2 == b.1*a.2
def pairs : List (Nat × Nat) := (List.range 6).flatMap fun q => (List.range 6).map fun z => (q,z)
def uniqueRow (p : Nat) : Bool :=
 pairs.all fun ((q,z)) =>
 pairs.all fun ((q',z')) =>
  (q==q' && z==z') || !(eqRat (obsSq p q z) (obsSq p q' z'))
theorem row0 : uniqueRow 0 = true := by decide
theorem row1 : uniqueRow 1 = true := by decide
theorem row2 : uniqueRow 2 = true := by decide
theorem row3 : uniqueRow 3 = true := by decide
theorem row4 : uniqueRow 4 = true := by decide
theorem row5 : uniqueRow 5 = true := by decide
theorem disjointCollision : eqRat (obsSq 0 1 2) (obsSq 3 4 5) = true := by decide
theorem collisionValue : eqRat (obsSq 0 1 2) (10201,576) = true := by decide
#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms disjointCollision
#print axioms collisionValue
end K251Resolving
