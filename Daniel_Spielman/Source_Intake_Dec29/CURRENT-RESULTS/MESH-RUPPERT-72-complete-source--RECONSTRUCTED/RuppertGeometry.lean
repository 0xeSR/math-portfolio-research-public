import ChewSource
import RuppertPacking
open Metric Set
open scoped RealInnerProductSpace
namespace Ruppert72
abbrev Circle := Chew89.Circle
abbrev IsDelaunay := Chew89.IsDelaunay
abbrev Conflict := Chew89.Conflict

def Triple (S : Set E) (t : Fin 3 → E) (c : Circle) : Prop :=
  0 < c.radius ∧ (∀ p ∈ S, c.radius ≤ dist p c.center) ∧
  AffineIndependent ℝ t ∧ ∀ i, t i ∈ S ∧ dist (t i) c.center = c.radius

lemma Triple.delaunay {S : Set E} {t : Fin 3 → E} {c : Circle} (h : Triple S t c) :
    IsDelaunay S c := ⟨h.1,h.2.1,t,h.2.2.1,h.2.2.2⟩

def Incident (S : Set E) (p q z : E) (c : Circle) : Prop := Triple S ![p,q,z] c

lemma Incident.touch_left {S : Set E} {p q z : E} {c : Circle}
    (h : Incident S p q z c) : dist p c.center = c.radius := by
  simpa [Incident] using (h.2.2.2 0).2
lemma Incident.touch_right {S : Set E} {p q z : E} {c : Circle}
    (h : Incident S p q z c) : dist q c.center = c.radius := by
  simpa [Incident] using (h.2.2.2 1).2
lemma Incident.touch_third {S : Set E} {p q z : E} {c : Circle}
    (h : Incident S p q z c) : dist z c.center = c.radius := by
  simpa [Incident] using (h.2.2.2 2).2
lemma Incident.third_mem {S : Set E} {p q z : E} {c : Circle}
    (h : Incident S p q z c) : z ∈ S := by
  simpa [Incident] using (h.2.2.2 2).1
lemma Incident.delaunay {S : Set E} {p q z : E} {c : Circle}
    (h : Incident S p q z c) : IsDelaunay S c := Triple.delaunay h

def Touches (p q : E) (c : Circle) : Prop :=
  dist p c.center = c.radius ∧ dist q c.center = c.radius

def Between (x y z : E) : Prop := ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β=1 ∧ z=α•x+β•y

structure EdgeFrame (S : Set E) (p q : E) where
  l : Circle
  r : Circle
  zl : E
  zr : E
  left : Incident S p q zl l
  right : Incident S p q zr r
  span : ∀ c, IsDelaunay S c → Touches p q c →
    Between l.center r.center c.center

lemma empty_of_subset {S T : Set E} {c : Circle} {t : Fin 3 → E} (h : Triple T t c)
    (hst : S ⊆ T) (ht : ∀ i, t i ∈ S) : Triple S t c :=
  ⟨h.1,fun p hp => h.2.1 p (hst hp),h.2.2.1,
    fun i => ⟨ht i,(h.2.2.2 i).2⟩⟩

def FullSpan (S : Set E) (p q : E) (f : EdgeFrame S p q) : Prop :=
  ∀ c, 0 < c.radius → (∀ z ∈ S, c.radius ≤ dist z c.center) →
    Touches p q c → Between f.l.center f.r.center c.center

lemma affine_gap {p z x y v : E} {α β : ℝ} (hab : α+β=1)
    (hv : v=α•x+β•y) :
    dist z v^2 - dist p v^2 =
      α*(dist z x^2-dist p x^2)+β*(dist z y^2-dist p y^2) := by
  subst v
  simp only [dist_eq_norm,norm_sub_sq_real,inner_add_right,inner_smul_right]
  linear_combination (‖p‖^2-‖z‖^2)*hab

theorem disk_cover {p z : E} {a b c : Circle}
    (ha : dist p a.center = a.radius) (hb : dist p b.center = b.radius)
    (hc : dist p c.center = c.radius) (hr : 0 ≤ c.radius)
    (hseg : Between a.center b.center c.center) (hz : dist z c.center ≤ c.radius) :
    dist z a.center ≤ a.radius ∨ dist z b.center ≤ b.radius := by
  obtain ⟨α,β,hα,hβ,hab,hv⟩ := hseg
  have he := affine_gap (p:=p) (z:=z) hab hv
  rw [ha,hb,hc] at he
  have hzc := (sq_le_sq₀ dist_nonneg hr).2 hz
  by_contra! h
  have ha0 : 0 ≤ a.radius := ha ▸ dist_nonneg
  have hb0 : 0 ≤ b.radius := hb ▸ dist_nonneg
  have h1 := (sq_lt_sq₀ ha0 dist_nonneg).2 h.1
  have h2 := (sq_lt_sq₀ hb0 dist_nonneg).2 h.2
  have hαβ : 0 < α ∨ 0 < β := by
    by_contra! hh; linarith
  rcases hαβ with h|h
  · nlinarith [mul_pos h (sub_pos.mpr h1),mul_nonneg hβ (sub_nonneg.mpr h2.le)]
  · nlinarith [mul_pos h (sub_pos.mpr h2),mul_nonneg hα (sub_nonneg.mpr h1.le)]

theorem endpoint_radius {p : E} {a b c : Circle}
    (ha : dist p a.center = a.radius) (hb : dist p b.center = b.radius)
    (hc : dist p c.center = c.radius)
    (hseg : Between a.center b.center c.center) : c.radius ≤ a.radius ∨ c.radius ≤ b.radius := by
  obtain ⟨α,β,hα,hβ,hab,hv⟩ := hseg
  have he : p-c.center = α•(p-a.center)+β•(p-b.center) := by
    calc
      _ = (α+β)•p-(α•a.center+β•b.center) := by rw [hab,one_smul,hv]
      _ = _ := by module
  have hh := norm_add_le (α•(p-a.center)) (β•(p-b.center))
  rw [←he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hα,abs_of_nonneg hβ,
    ←dist_eq_norm,←dist_eq_norm,←dist_eq_norm,ha,hb,hc] at hh
  by_contra! h
  have hpos : 0 < α ∨ 0 < β := by by_contra! h'; linarith
  have hsum := congrArg (fun x : ℝ => x*c.radius) hab
  rcases hpos with hα'|hβ'
  · nlinarith only [hh,hsum,mul_pos hα' (sub_pos.mpr h.1),mul_nonneg hβ (sub_nonneg.mpr h.2.le)]
  · nlinarith only [hh,hsum,mul_pos hβ' (sub_pos.mpr h.2),mul_nonneg hα (sub_nonneg.mpr h.1.le)]

#print axioms disk_cover
#print axioms endpoint_radius
end Ruppert72
