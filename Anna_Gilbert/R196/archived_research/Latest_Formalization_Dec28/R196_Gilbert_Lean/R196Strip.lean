import R196Incidence
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R196Strip
open GilbertSix Lean.Grind
variable {N M : Nat}

inductive SV
| A | B | Ap | Bp | m0 | m1
deriving DecidableEq

inductive SE
| u0 | u1 | u2 | heavy
deriving DecidableEq

def ends : SE → SV × SV
| .u0 => (.B,.m0)
| .u1 => (.m0,.m1)
| .u2 => (.m1,.Ap)
| .heavy => (.A,.Bp)

def vertex (H : Host N M) (e : Fin M) : SV → V N M
| .A => portA H e false
| .B => portB H e false
| .Ap => portA H e true
| .Bp => portB H e true
| .m0 => .mid e 0
| .m1 => .mid e 1

def edge (e : Fin M) : SE → E N M
| .u0 => .strip1 e | .u1 => .strip2 e | .u2 => .strip3 e | .heavy => .stripHeavy e

theorem vertex_injective (H : Host N M) (e : Fin M) (a b : SV)
    (h : vertex H e a=vertex H e b) : a=b := by
  have hne := host_distinct H e
  have h0 := port_nonloop (H.port e false)
  have h1 := port_nonloop (H.port e true)
  cases a <;> cases b <;> first | rfl | (simp [vertex,portA,portB] at h <;> grind)

theorem actual_edge_ends (H : Host N M) (e : Fin M) (s : SE) :
    GilbertSix.ends H (edge e s)=
      (vertex H e (ends s).1,vertex H e (ends s).2) := by cases s <;> rfl

theorem actual_edge_injective (e f : Fin M) (s t : SE) :
    edge (N:=N) e s=edge f t → e=f ∧ s=t := by
  cases s <;> cases t <;> simp [edge]

section Field
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def pos : SV → K×K
| .A => (0,1) | .B => (0,0)
| .Ap => (3,0) | .Bp => (3,1)
| .m0 => (1,0) | .m1 => (2,0)

def point (s : SE) (t : K) : K×K :=
  let u := pos (ends s).1
  let v := pos (ends s).2
  (R196Local.mix u.1 v.1 t,R196Local.mix u.2 v.2 t)

def region (s : SE) (p : K×K) : Prop :=
  match s with
  | .u0 => 0<p.1 ∧ p.1<1 ∧ p.2=0
  | .u1 => 1<p.1 ∧ p.1<2 ∧ p.2=0
  | .u2 => 2<p.1 ∧ p.1<3 ∧ p.2=0
  | .heavy => 0<p.1 ∧ p.1<3 ∧ p.2=1

theorem point_region (s : SE) (t : K) (h0 : 0<t) (h1 : t<1) :
    region s (point s t) := by
  cases s <;> simp [region,point,pos,ends,R196Local.mix] <;> grind

theorem region_disjoint (s t : SE) (p : K×K) (hne : s≠t)
    (hs : region s p) (ht : region t p) : False := by
  cases s <;> cases t <;> try exact hne rfl
  all_goals simp only [region] at hs ht; grind

theorem no_cross (s t : SE) (x y : K) (hne : s≠t)
    (hx0 : 0<x) (hx1 : x<1) (hy0 : 0<y) (hy1 : y<1) : point s x ≠ point t y := by
  intro h
  have hs := point_region s x hx0 hx1
  have ht := point_region t y hy0 hy1
  rw [←h] at ht
  exact region_disjoint s t _ hne hs ht

theorem no_vertex_on_open (s : SE) (v : SV) (t : K) (h0 : 0<t) (h1 : t<1) :
    pos (K:=K) v ≠ point s t := by
  intro h
  have hs := point_region s t h0 h1
  rw [←h] at hs
  cases s <;> cases v <;> simp [region,pos] at hs <;> grind

theorem pos_injective (a b : SV) (h : pos (K:=K) a=pos b) : a=b := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases a <;> cases b <;> first | rfl | (simp [pos] at hx hy; grind)

theorem opposite_port_orientation :
    (pos (K:=K) SV.A).2=1 ∧ (pos (K:=K) SV.B).2=0 ∧
    (pos (K:=K) SV.Ap).2=0 ∧ (pos (K:=K) SV.Bp).2=1 := by exact ⟨rfl,rfl,rfl,rfl⟩

end Field

#print axioms vertex_injective
#print axioms actual_edge_ends
#print axioms actual_edge_injective
#print axioms point_region
#print axioms region_disjoint
#print axioms no_cross
#print axioms no_vertex_on_open
#print axioms pos_injective
#print axioms opposite_port_orientation
end R196Strip

