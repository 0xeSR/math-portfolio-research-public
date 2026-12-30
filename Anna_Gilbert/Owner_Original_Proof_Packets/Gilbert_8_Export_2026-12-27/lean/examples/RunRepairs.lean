import RepairOutput

/-! Exercise the compiled Q3 function. The first columns are vertex
count, input edge count, mode and optimum. Each further line is
a, b, original weight, repaired weight. -/
namespace RepairExamples
abbrev Edge := ℕ × ℕ × ℕ

def diamond (seed : ℕ) : List Edge :=
  [(0,1,1+seed%5),(0,2,1+seed/5%5),(1,2,1+seed/25%3),(0,3,1+seed/75%2),(1,3,1)]

def run (n : ℕ) (E : List Edge) (mode : Bool) : IO Unit := do
  let D := (E.map (fun p => s(p.1,p.2.1))).toFinset
  let w (e : Sym2 ℕ) :=
    ((E.find? (fun p => s(p.1,p.2.1) == e)).map (fun p => p.2.2)).getD 1
  match Gilbert.RepairOutput.repair (Finset.range n) D w mode with
  | none => throw (IO.userError "compilation failed")
  | some (k,r) =>
    IO.println s!"{n} {E.length} {mode} {k}"
    for (a,b,c) in E do
      IO.println s!"{a} {b} {c} {r s(a,b)}"

def cases : List (ℕ × List Edge) :=
  [(0,[]),(1,[]),(2,[(0,1,3)]),(4,[(0,1,8),(0,2,1),(1,2,1),(0,3,1),(1,3,1)]),
   (8,[(0,1,9),(0,2,2),(1,2,4),(4,5,1),(5,6,1),(4,6,7)]),
   (6,[(0,1,2^100),(1,2,9),(2,3,4),(3,0,3),(1,4,1),(4,5,6),(5,2,1)])] ++
  ((List.range 150).map fun seed => (4,diamond seed))

end RepairExamples
def main : IO Unit := do
  for (n,edges) in RepairExamples.cases do
    for b in [false,true] do
      RepairExamples.run n edges b
