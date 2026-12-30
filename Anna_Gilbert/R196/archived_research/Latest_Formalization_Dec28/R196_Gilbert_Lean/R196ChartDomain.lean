import R196Strip
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R196ChartDomain
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

def triangle (p : R196Local.Bary K) : Prop :=
  0≤p.x ∧ 0≤p.y ∧ 0≤p.z ∧ p.x+p.y+p.z=12

def cylinder (p : K×K) : Prop := 0<p.1 ∧ p.1<3 ∧ 0≤p.2 ∧ p.2≤1

theorem vertex_triangle (i : Fin 7) : triangle (R196Local.pos (K:=K) i) :=
  ⟨(R196Local.pos_nonnegative i).1,(R196Local.pos_nonnegative i).2.1,
    (R196Local.pos_nonnegative i).2.2,R196Local.pos_sum i⟩

theorem local_point_triangle (e : R196Local.LEdge) (t : K) (h0 : 0≤t) (h1 : t≤1) :
    triangle (R196Local.point e t) := by
  cases e <;> simp [triangle,R196Local.point,R196Local.seg,R196Local.ends,R196Local.pos,R196Local.mix] <;> grind

theorem strip_point_cylinder (s : R196Strip.SE) (t : K) (h0 : 0<t) (h1 : t<1) :
    cylinder (R196Strip.point s t) := by
  have h := R196Strip.point_region s t h0 h1
  cases s <;> simp [R196Strip.region] at h <;> unfold cylinder <;> grind

theorem mid0_cylinder : cylinder (R196Strip.pos (K:=K) .m0) := by simp [cylinder,R196Strip.pos]; grind

theorem mid1_cylinder : cylinder (R196Strip.pos (K:=K) .m1) := by simp [cylinder,R196Strip.pos]; grind

theorem local_point_zero (e : R196Local.LEdge) :
    R196Local.point (K:=K) e 0=R196Local.pos (R196Local.ends e).1 := by
  cases e <;> simp [R196Local.point,R196Local.seg,R196Local.ends,R196Local.pos,R196Local.mix] <;> grind

theorem local_point_one (e : R196Local.LEdge) :
    R196Local.point (K:=K) e 1=R196Local.pos (R196Local.ends e).2 := by
  cases e <;> simp [R196Local.point,R196Local.seg,R196Local.ends,R196Local.pos,R196Local.mix] <;> grind

theorem strip_point_zero (e : R196Strip.SE) :
    R196Strip.point (K:=K) e 0=R196Strip.pos (R196Strip.ends e).1 := by
  cases e <;> simp [R196Strip.point,R196Strip.ends,R196Strip.pos,R196Local.mix] <;> grind

theorem strip_point_one (e : R196Strip.SE) :
    R196Strip.point (K:=K) e 1=R196Strip.pos (R196Strip.ends e).2 := by
  cases e <;> simp [R196Strip.point,R196Strip.ends,R196Strip.pos,R196Local.mix] <;> grind

theorem local_parameter_inj (e : R196Local.LEdge) (t u : K)
    (h : R196Local.point e t=R196Local.point e u) : t=u := by
  have hx := congrArg R196Local.Bary.x h
  have hy := congrArg R196Local.Bary.y h
  cases e <;> simp [R196Local.point,R196Local.seg,R196Local.ends,R196Local.pos,R196Local.mix] at hx hy <;> grind

theorem strip_parameter_inj (e : R196Strip.SE) (t u : K)
    (h : R196Strip.point e t=R196Strip.point e u) : t=u := by
  have hx := congrArg Prod.fst h
  cases e <;> simp [R196Strip.point,R196Strip.ends,R196Strip.pos,R196Local.mix] at hx <;> grind

#print axioms vertex_triangle
#print axioms local_point_triangle
#print axioms strip_point_cylinder
#print axioms mid0_cylinder
#print axioms mid1_cylinder
#print axioms local_point_zero
#print axioms local_point_one
#print axioms strip_point_zero
#print axioms strip_point_one
#print axioms local_parameter_inj
#print axioms strip_parameter_inj
end R196ChartDomain

