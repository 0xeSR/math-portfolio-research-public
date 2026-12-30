import Std
namespace CornerMacro
abbrev Aff := Int × Int
abbrev Quad := Int × Int × Int
def square (s : Aff) : Quad := (s.1^2, 2*s.1*s.2, s.2^2)
def sub (a b : Quad) : Quad := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def scale (k : Int) (q : Quad) : Quad := (k*q.1,k*q.2.1,k*q.2.2)
def bernsteinOK (dnum dden : Int) (p : Quad) : Bool :=
 let (c,b,a) := p
 c > 0 && 2*dden*c+dnum*b>0 &&
   dden^2*c+dnum*dden*b+dnum^2*a>0
def checkRates (den num dnum dden : Int) : Quad → List Aff → Bool
 | _, [] => true
 | remaining, s::ss =>
   let q := square s
   bernsteinOK dnum dden (sub (scale den q) (scale num remaining))
    && checkRates den num dnum dden (sub remaining q) ss

def cornerSides : List Aff := [(4,5),(3,2),(3,-5),(2,13),(2,-1),(2,-1),(1,3),(1,-18)]
def interiorSides : List Aff := [(4,13),(3,-6),(3,-13),(2,10),(2,10),(2,-4),(1,-2),(1,-2)]

theorem allCornerBernstein : checkRates 10000 2557 57 2500 (49,49,0) cornerSides = true := by decide
theorem allInteriorBernstein : checkRates 5000 1281 31 1250 (49,49,0) interiorSides = true := by decide

def endpointPositive (num den : Int) (s : Aff) : Bool :=
    s.1>0 && den*s.1+num*s.2>0
def cornerXDifferences : List Aff := [(2,-1),(1,3),(2,-8),(1,-18),(1,31)]
def cornerYDifferences : List Aff := [(3,2),(1,3),(1,-4),(1,17),(1,-18)]
def interiorXDifferences : List Aff := [(3,-13),(1,26),(1,-16),(1,12),(1,-2)]
def interiorYDifferences : List Aff := [(3,-6),(1,19),(1,-23),(1,-2),(1,-2),(2,10)]

theorem positiveCornerBoundaries :
    (cornerXDifferences++cornerYDifferences).all (endpointPositive 57 2500) = true := by decide
theorem positiveInteriorBoundaries :
    (interiorXDifferences++interiorYDifferences).all (endpointPositive 31 1250) = true := by decide

theorem cornerResidualAspect : (2557:Nat)*(2500+31*57) < 10000*(2500-18*57) := by decide
theorem interiorResidualAspect : (1281:Nat)*(1250+26*31) < 5000*(1250-23*31) := by decide
theorem cornerRowThreshold : (10000+2557:Nat)*(5000+2557) ≤ 10000^2 := by decide
theorem interiorRowThreshold : (5000+1281:Nat)*(2500+1281) ≤ 5000^2 := by decide
theorem cornerFullAllowed : (10000+2557:Nat)*2557 < 10000^2 := by decide
theorem interiorFullAllowed : (5000+1281:Nat)*1281 < 5000^2 := by decide
#print axioms allCornerBernstein
#print axioms allInteriorBernstein
#print axioms positiveCornerBoundaries
#print axioms cornerResidualAspect
#print axioms cornerRowThreshold
end CornerMacro
