import GilbertSix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R196Local
open Lean.Grind GilbertRail
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

structure Bary (K : Type) where
  x : K
  y : K
  z : K
  deriving DecidableEq

def pos (i : Fin 7) : Bary K :=
  if i=0 then ⟨1,6,5⟩ else
  if i=1 then ⟨0,0,12⟩ else
  if i=2 then ⟨6,1,5⟩ else
  if i=3 then ⟨12,0,0⟩ else
  if i=4 then ⟨8,3,1⟩ else
  if i=5 then ⟨3,8,1⟩ else ⟨0,12,0⟩

inductive LEdge
| c0 | c1 | c2 | c3 | c4 | c5 | heavy | port0 | port1 | port2
deriving DecidableEq

def ends : LEdge → Fin 7 × Fin 7
| .c0 => (0,1) | .c1 => (1,2) | .c2 => (2,3)
| .c3 => (3,4) | .c4 => (4,5) | .c5 => (5,6)
| .heavy => (0,6)
| .port0 => (1,3) | .port1 => (3,6) | .port2 => (6,1)

def mix (u v t : K) : K := (1-t)*u+t*v

def seg (a b : Bary K) (t : K) : Bary K :=
  ⟨mix a.x b.x t,mix a.y b.y t,mix a.z b.z t⟩

def point (e : LEdge) (t : K) : Bary K :=
  seg (pos (ends e).1) (pos (ends e).2) t

def nearX (p : Bary K) : Prop := 0<p.x ∧ 0<p.y ∧ 0<p.z ∧ p.x<p.y ∧ p.x<p.z

def nearY (p : Bary K) : Prop := 0<p.x ∧ 0<p.y ∧ 0<p.z ∧ p.y<p.x ∧ p.y<p.z

def nearZ (p : Bary K) : Prop := 0<p.x ∧ 0<p.y ∧ 0<p.z ∧ p.z<p.x ∧ p.z<p.y

def region (e : LEdge) (p : Bary K) : Prop :=
  match e with
  | .c0 => nearX p ∧ 0<p.y ∧ p.y<6
  | .heavy => nearX p ∧ 6<p.y ∧ p.y<12
  | .c1 => nearY p ∧ 0<p.x ∧ p.x<6
  | .c2 => nearY p ∧ 6<p.x ∧ p.x<12
  | .c3 => nearZ p ∧ 8<p.x ∧ p.x<12
  | .c4 => nearZ p ∧ 3<p.x ∧ p.x<8
  | .c5 => nearZ p ∧ 0<p.x ∧ p.x<3
  | .port0 => p.y=0 ∧ 0<p.x ∧ 0<p.z
  | .port1 => p.z=0 ∧ 0<p.x ∧ 0<p.y
  | .port2 => p.x=0 ∧ 0<p.y ∧ 0<p.z

theorem point_in_region (e : LEdge) (t : K) (h0 : 0<t) (h1 : t<1) :
    region e (point e t) := by
  cases e <;> simp [region,point,seg,ends,pos,nearX,nearY,nearZ,mix] <;> grind

theorem regions_disjoint (e f : LEdge) (p : Bary K) (hne : e≠f)
    (he : region e p) (hf : region f p) : False := by
  cases e <;> cases f <;> try exact hne rfl
  all_goals simp only [region,nearX,nearY,nearZ] at he hf; grind

theorem open_segment_disjoint (e f : LEdge) (t u : K)
    (hne : e≠f) (ht0 : 0<t) (ht1 : t<1) (hu0 : 0<u) (hu1 : u<1) :
    point e t ≠ point f u := by
  intro he
  have h := point_in_region e t ht0 ht1
  have h' := point_in_region f u hu0 hu1
  rw [←he] at h'
  exact regions_disjoint e f _ hne h h'

theorem pos_sum (i : Fin 7) :
    (pos (K:=K) i).x+(pos (K:=K) i).y+(pos (K:=K) i).z=12 := by
  have hi : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases hi with h|h|h|h|h|h|h <;> subst i <;> simp [pos] <;> grind

theorem pos_nonnegative (i : Fin 7) :
    0≤(pos (K:=K) i).x ∧ 0≤(pos (K:=K) i).y ∧ 0≤(pos (K:=K) i).z := by
  have hi : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases hi with h|h|h|h|h|h|h <;> subst i <;> simp [pos] <;> grind

theorem pos_injective (i j : Fin 7) (h : pos (K:=K) i=pos j) : i=j := by
  have hi : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  have hj : j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6 := by omega
  have hx := congrArg Bary.x h
  have hy := congrArg Bary.y h
  rcases hi with h'|h'|h'|h'|h'|h'|h' <;> subst i <;>
    rcases hj with h'|h'|h'|h'|h'|h'|h' <;> subst j <;>
    first | rfl | (simp [pos] at hx hy; grind)

theorem no_vertex_in_open_segment (e : LEdge) (i : Fin 7) (t : K)
    (h0 : 0<t) (h1 : t<1) : pos (K:=K) i ≠ point e t := by
  intro he
  have h := point_in_region e t h0 h1
  rw [←he] at h
  have hi : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  cases e <;> rcases hi with h'|h'|h'|h'|h'|h'|h' <;> subst i <;>
    simp [region,pos,nearX,nearY,nearZ] at h <;> grind

theorem port_boundary (p : Fin 3) :
    let a := pos (K:=K) (GilbertSix.A p)
    let b := pos (K:=K) (GilbertSix.B p)
    (a.x=0 ∧ b.x=0) ∨ (a.y=0 ∧ b.y=0) ∨ (a.z=0 ∧ b.z=0) := by
  have hp : p=0∨p=1∨p=2 := by omega
  rcases hp with h|h|h <;> subst p
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact Or.inl ⟨rfl,rfl⟩

#print axioms point_in_region
#print axioms regions_disjoint
#print axioms open_segment_disjoint
#print axioms pos_sum
#print axioms pos_nonnegative
#print axioms pos_injective
#print axioms no_vertex_in_open_segment
#print axioms port_boundary
end R196Local

