import GilbertSix
namespace GilbertPlanarGadget
abbrev Pt := Int × Int
def pt : Fin 13 → Pt := fun j =>
  if j.val = 0 then (1,6) else
  if j.val = 1 then (0,0) else
  if j.val = 2 then (6,1) else
  if j.val = 3 then (12,0) else
  if j.val = 4 then (8,3) else
  if j.val = 5 then (3,8) else
  if j.val = 6 then (0,12) else
  if j.val = 7 then (-1,-3) else
  if j.val = 8 then (12,-3) else
  if j.val = 9 then (15,1) else
  if j.val = 10 then (1,15) else
  if j.val = 11 then (-3,12) else (-3,0)
def ed : Fin 16 → Fin 13 × Fin 13 := fun j =>
  if h : j.val < 6 then (⟨j.val, by omega⟩, ⟨j.val+1, by omega⟩)
  else if j.val=6 then (0,6)
  else if j.val=7 then (1,3)
  else if j.val=8 then (3,6)
  else if j.val=9 then (6,1)
  else if j.val=10 then (1,7)
  else if j.val=11 then (3,8)
  else if j.val=12 then (3,9)
  else if j.val=13 then (6,10)
  else if j.val=14 then (6,11) else (1,12)
def det (a b c:Pt) : Int :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def sameSide (a b c d : Pt) : Prop :=
  (0 < det a b c ∧ 0 < det a b d) ∨ (det a b c < 0 ∧ det a b d < 0)
instance (a b c d : Pt) : Decidable (sameSide a b c d) := by unfold sameSide; infer_instance
def apart (p q : Fin 13 × Fin 13) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
instance (p q : Fin 13 × Fin 13) : Decidable (apart p q) := by unfold apart; infer_instance
theorem distinct (u v : Fin 13) : pt u = pt v → u=v := by decide +revert
theorem separation (i j:Fin 16) : apart (ed i) (ed j) →
  sameSide (pt (ed i).1) (pt (ed i).2) (pt (ed j).1) (pt (ed j).2) ∨
  sameSide (pt (ed j).1) (pt (ed j).2) (pt (ed i).1) (pt (ed i).2) ∨
  (max (pt (ed i).1).1 (pt (ed i).2).1 < min (pt (ed j).1).1 (pt (ed j).2).1) ∨
  (max (pt (ed j).1).1 (pt (ed j).2).1 < min (pt (ed i).1).1 (pt (ed i).2).1) ∨
  (max (pt (ed i).1).2 (pt (ed i).2).2 < min (pt (ed j).1).2 (pt (ed j).2).2) ∨
  (max (pt (ed j).1).2 (pt (ed j).2).2 < min (pt (ed i).1).2 (pt (ed i).2).2) := by decide +revert
def incident (i : Fin 16) (u : Fin 13) : Prop := (ed i).1=u ∨ (ed i).2=u
instance (i : Fin 16) (u : Fin 13) : Decidable (incident i u) := by unfold incident; infer_instance
def other (i : Fin 16) (u : Fin 13) := if (ed i).1=u then (ed i).2 else (ed i).1
def dot (a b c : Pt) : Int := (b.1-a.1)*(c.1-a.1)+(b.2-a.2)*(c.2-a.2)
theorem incident_only_point (i j:Fin 16)(u:Fin 13) : i≠j → incident i u → incident j u →
  det (pt u) (pt (other i u)) (pt (other j u)) ≠ 0 ∨
  dot (pt u) (pt (other i u)) (pt (other j u)) < 0 := by decide +revert
theorem nonendpoint_vertex (i : Fin 16)(u:Fin 13) : ¬ incident i u →
   det (pt (ed i).1) (pt (ed i).2) (pt u) ≠ 0 ∨
   dot (pt u) (pt (ed i).1) (pt (ed i).2) > 0 := by decide +revert
def dock (i : Fin 6) : Fin 13 := ⟨i.val+7, by omega⟩
def dockNext (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6, by omega⟩
theorem dock_convex (i j : Fin 6) : j ≠ i → j ≠ dockNext i →
  0 < det (pt (dock i)) (pt (dock (dockNext i))) (pt (dock j)) := by decide +revert
theorem gadget_inside (i : Fin 6)(u : Fin 7) :
  0 < det (pt (dock i)) (pt (dock (dockNext i))) (pt ⟨u.val,by omega⟩) := by decide +revert
#print axioms separation
#print axioms incident_only_point
#print axioms nonendpoint_vertex
#print axioms dock_convex
#print axioms gadget_inside
def lift7 (v:Fin 7): Fin 13 := ⟨v.val, by omega⟩
def eChain (i:Fin 6):Fin 16 := ⟨i.val, by omega⟩
def ePort (p:Fin 3):Fin 16 := ⟨p.val+7,by omega⟩
def eDockA (p:Fin 3):Fin 16 := ⟨2*p.val+10,by omega⟩
def eDockB (p:Fin 3):Fin 16 := ⟨2*p.val+11,by omega⟩
theorem chain_match (i:Fin 6): ed (eChain i) = (lift7 (GilbertSix.ci i), lift7 (GilbertSix.cj i)) := by decide +revert
theorem heavy_match : ed 6 = (lift7 0,lift7 6) := by decide
theorem port_match (p:Fin 3): ed (ePort p) = (lift7 (GilbertSix.A p), lift7 (GilbertSix.B p)) := by decide +revert
theorem dockA_match (p:Fin 3): ed (eDockA p) = (lift7 (GilbertSix.A p),dock ⟨2*p.val,by omega⟩) := by decide +revert
theorem dockB_match (p:Fin 3): ed (eDockB p) = (lift7 (GilbertSix.B p),dock ⟨2*p.val+1,by omega⟩) := by decide +revert
#print axioms chain_match
#print axioms heavy_match
#print axioms port_match
#print axioms dockA_match
#print axioms dockB_match
end GilbertPlanarGadget
