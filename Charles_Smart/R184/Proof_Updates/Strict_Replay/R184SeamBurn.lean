import Std
namespace R184SeamBurn

-- A directed path of seam vertices. Membership of a later point forces
-- membership of its predecessor; a missing endpoint burns the whole path.
theorem burn_path (present : Nat→Prop) (n : Nat) (h0 : ¬present 0)
    (back : ∀ i<n, present (i+1) → present i) :
    ∀ i≤n, ¬present i := by
  intro i
  induction i with
  | zero => intro; exact h0
  | succ i ih =>
    intro hi hp
    exact (ih (by omega)) (back i (by omega) hp)

-- Square mask bits: +horizontal, +vertical, -horizontal, -vertical.
def has (m k : Nat) : Bool := m.testBit k
def count (m : Nat) : Nat := (List.range 4).countP (fun k => has m k)
def horizontalPair (m : Nat) : Bool := has m 0 && has m 2
def rule (a b : Int) (m : Nat) : Bool :=
  if a=0 && b=0 then count m=4
  else if a=1 && b= -1 then horizontalPair m
  else if a=1 && b=0 then horizontalPair m || decide (3≤count m)
  else if a=1 && b=1 then decide (2≤count m)
  else decide (1≤count m)

-- Exact local seam consequence: type (0,0) forces all edges; type (1,-1)
-- forces the two horizontal edges. At a horizontal-through triple (1,0),
-- missing any two of its three seam directions makes the rule impossible.
theorem all_four_mask :
    (List.range 16).all (fun m => !rule 0 0 m || decide (m=15)) = true := by decide +kernel
theorem straight_horizontal :
    (List.range 16).all (fun m => !rule 1 (-1) m || horizontalPair m) = true := by decide +kernel
theorem horizontal_triple_north :
    (List.range 16).all (fun m =>
       !rule 1 0 m || decide (2≤ (([0,1,2] : List Nat).countP (fun k => has m k)))) = true := by decide +kernel
theorem horizontal_triple_south :
    (List.range 16).all (fun m =>
       !rule 1 0 m || decide (2≤ (([0,2,3] : List Nat).countP (fun k => has m k)))) = true := by decide +kernel

-- Local topological fact around an overlap vertex: the R cells are a
-- nonempty connected cyclic interval (no two-opposite-cell pinch).
-- If the non-R cells have both A-only and A'-only colors, then those
-- colors touch across an incident edge. This is the connector endpoint.
-- Values 0=R, 1=A-only, 2=A'-only; cyclic order of four cells.
def colorAt (cs : List Nat) (i : Nat) : Nat := cs.getD (i%4) 3
def validColors (cs : List Nat) : Bool :=
  cs.contains 0 && cs.contains 1 && cs.contains 2 &&
  !(decide (cs=[0,1,0,2]) || decide (cs=[0,2,0,1]) ||
    decide (cs=[1,0,2,0]) || decide (cs=[2,0,1,0]))
def connector (cs : List Nat) : Bool :=
  (List.range 4).any (fun i =>
    (colorAt cs i=1 && colorAt cs (i+1)=2) ||
    (colorAt cs i=2 && colorAt cs (i+1)=1))
def allColors : List (List Nat) :=
  (List.range 3).flatMap (fun a =>
    (List.range 3).flatMap (fun b =>
      (List.range 3).flatMap (fun c =>
        (List.range 3).map (fun d => [a,b,c,d]))))
theorem overlap_boundary_connector :
    allColors.all (fun cs => !validColors cs || connector cs) = true := by decide +kernel
theorem overlap_three_cells :
    allColors.all (fun cs => !validColors cs ||
      decide (3≤ cs.countP (fun k => k=0 || k=1)) ||
      decide (3≤ cs.countP (fun k => k=0 || k=2))) = true := by decide +kernel

#print axioms burn_path
#print axioms all_four_mask
#print axioms straight_horizontal
#print axioms horizontal_triple_north
#print axioms horizontal_triple_south
#print axioms overlap_boundary_connector
#print axioms overlap_three_cells
end R184SeamBurn
