import GilbertExecutableRepair
open GilbertExecutableRepair
def adj (x y : Nat) : Bool := x < 3 && y < 3 && x != y
def weight (x y : Nat) : Nat := if (x == 0 && y == 2) || (x == 2 && y == 0) then 6 else 1
def heavy (x y : Nat) : Nat := if (x == 0 && y == 2) || (x == 2 && y == 0) then 2^100 else 1
def tuple (r : RepairResult Nat) := (r.budget,r.edges,r.values)
#eval (repairBags [[0,1,2]] adj weight false).map tuple
#eval (repairBags [[0,1,2]] adj weight true).map tuple
#eval (repairBags [[0,1,2],[3],[4]] adj weight true).map tuple
#eval (repairBags [[0],[5]] (fun _ _ : Nat => false) (fun _ _ => 1) true).map tuple
#eval (repairBags [[0,1,2]] adj heavy true).map tuple
