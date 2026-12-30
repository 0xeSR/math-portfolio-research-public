import Std
namespace R194PowerClosure
open Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Exponents represent n^(a/1000) N^(p ξ/2); all entries are exact. -/
abbrev Pow := Int × Int
def add (a b : Pow) : Pow := (a.1+b.1, a.2+b.2)
def listAdd (xs : List Pow) : Pow := xs.foldl add (0,0)
def U : List Pow := [(0,2),(0,4),(0,6),(0,10),(250,12),(354,12),(434,12),(500,14)]
def V : List Pow := [(0,10),(0,16),(30,16),(300,16),(400,16),(470,16),(550,16),(820,16)]
def H : List Pow := [(0,0),(0,0),(0,0),(0,7),(177,11),(342,12),(427,13),(500,10),(750,22)]
def J : List Pow := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,14),(250,22)]
def pick (xs : List Pow) (k : Nat) : Pow := xs[k-1]?.getD (0,0)
def range1 (k : Nat) := (List.range k).map (·+1)
def splits (k : Nat) := (range1 (k-1)).map (fun n => (n+1,k+1-n))
def openTerms (k : Nat) : List Pow :=
  ((range1 k).flatMap fun l =>
    let o := k+1-l
    [add (pick H l) (pick H o), listAdd [(-500,0),pick V 1,pick H l,pick H o]]) ++
  ((range1 k).flatMap fun l =>
    ((range1 k).filter fun m => 1 ≤ k+2-l-m && k+2-l-m ≤ k).map fun m =>
      listAdd [pick H l,pick H m,pick H (k+2-l-m)]) ++
  ((splits k).flatMap fun (l,o) =>
    (if 2<l then [pick U o] else []) ++
    (if 2<o && l<k then [pick U l] else []) ++
    [listAdd [(-500,0),pick U l,pick U o]] ++
    (if l=k && o=2 then [add (-500,0) (pick V k)] else []))
def closedTerms (k : Nat) : List Pow :=
  [pick H (k+1)] ++
  ((range1 (k+1)).map fun l => add (pick H l) (pick H (k+2-l))) ++
  (if k=1 then [listAdd [(-500,0),pick V 1,pick U 2]]
   else [add (pick V 1) (pick J (k+1))]) ++
  ((splits k).flatMap fun (l,o) =>
    (if 2<l && o<k then [pick V o] else []) ++
    (if 2<o && l<k then [pick V l] else []) ++
    [listAdd [(-500,0),pick V l,pick U o]])
def improves (x target : Pow) : Bool :=
  (x.1 < target.1 && x.2-target.2 ≤ 80) ||
  (x.1=target.1 && x.2+2 ≤ target.2)
def allChecks : List Bool := (range1 8).flatMap fun k =>
  (openTerms k).map (fun z => improves z (pick U k)) ++
  (closedTerms k).map (fun z => improves z (pick V k))
theorem exact_count : allChecks.length = 399 := by decide
theorem all_399_improve : allChecks.all id = true := by decide
/-- Integer triple exponents are dense enough to beat the worst ξ exponent.
    ξ = δ/10^6, a n-exponent gap of 1/1000, and n≥N^δ yield a
    margin of 1000 ξ before a possible penalty of pick most 40 ξ. -/
theorem strict_gap_budget (a target p pt : Int)
    (ha : a < target) (hp : p-pt ≤ 80) :
    2000*(target-a) - (p-pt) ≥ 2 := by omega
theorem tie_gap_budget (p pt : Int)(h : p+2 ≤ pt) : pt-p ≥ 2 := by omega
#print axioms exact_count
#print axioms all_399_improve
#print axioms strict_gap_budget
#print axioms tie_gap_budget
end R194PowerClosure
