import ChewPacking
open Metric Set
open scoped RealInnerProductSpace
namespace Chew89

structure Circle where
  center : E
  radius : ℝ

/-- Empty circle through three noncollinear sites: actual Delaunay circle definition. -/
def IsDelaunay (S : Set E) (c : Circle) : Prop :=
  0 < c.radius ∧ (∀ p ∈ S, c.radius ≤ dist p c.center) ∧
    ∃ t : Fin 3 → E, AffineIndependent ℝ t ∧
      ∀ i, t i ∈ S ∧ dist (t i) c.center = c.radius

lemma touching {S : Set E} {c : Circle} (h : IsDelaunay S c) :
    ∃ p ∈ S, dist p c.center = c.radius := by
  obtain ⟨t,_,ht⟩ := h.2.2
  exact ⟨t 0,(ht 0).1,(ht 0).2⟩

def Candidate (S : Set E) (threshold : ℝ) (c : Circle) :=
  IsDelaunay S c ∧ threshold < c.radius

def Conflict (a b : Circle) : Prop :=
  dist a.center b.center ≤ a.radius ∧ dist a.center b.center ≤ b.radius

/-- Actual maximal-independent insertion step, including the full point-set update. -/
structure Round (S T : Set E) (threshold : ℝ) where
  chosen : Set Circle
  allowed : ∀ c ∈ chosen, Candidate S threshold c
  independent : ∀ a ∈ chosen, ∀ b ∈ chosen, a ≠ b → ¬ Conflict a b
  maximal : ∀ c, Candidate S threshold c →
    c ∈ chosen ∨ ∃ d ∈ chosen, Conflict c d
  update : T = S ∪ Circle.center '' chosen

lemma Round.included {S T : Set E} {t : ℝ} (step : Round S T t) : S ⊆ T := by
  rw [step.update]
  exact subset_union_left

lemma Round.inserted {S T : Set E} {t : ℝ} (step : Round S T t) {c : Circle}
    (h : c ∈ step.chosen) : c.center ∈ T := by
  rw [step.update]
  exact Or.inr ⟨c,h,rfl⟩

/-- Voronoi/Delaunay geometry interface. For a nonempty periodic point set,
each Voronoi cell is the convex hull of its vertices, which are Delaunay
circle centers touching the cell's defining site. -/
def VoronoiGeometry (S : Set E) : Prop :=
  (∀ x : E, ∃ p ∈ S, ∀ q ∈ S, dist x p ≤ dist x q) ∧
  (∀ x p : E, p ∈ S → (∀ q ∈ S, dist x p ≤ dist x q) →
    x ∈ convexHull ℝ {v : E | ∃ c : Circle, IsDelaunay S c ∧
      c.center = v ∧ dist p c.center = c.radius})

lemma angle_from_hull {V : Set E} {x p : E} (hx : x ∈ convexHull ℝ V) :
    ∃ v ∈ V, 0 ≤ ⟪x-p,v-x⟫ := by
  by_contra! h
  let f : E →ₗ[ℝ] ℝ := ((innerSL ℝ) (x-p)).toLinearMap
  have hf (v : E) : f v = ⟪x-p,v⟫ := rfl
  have hs : V ⊆ {v : E | f v < f x} := by
    intro v hv
    change f v < f x
    have hh := h v hv
    rw [inner_sub_right] at hh
    rw [hf,hf]
    linarith
  have ht := convexHull_min hs (convex_halfSpace_lt f.isLinear (f x)) hx
  exact (lt_irrefl (f x)) ht

/-- A current empty Delaunay circle center is available near any point, with
the exact right angle bound (rather than source's relaxed 3/4 bound). -/
theorem current_circle {S : Set E} (hgeo : VoronoiGeometry S) (x : E) :
    ∃ p ∈ S, ∃ c : Circle, IsDelaunay S c ∧
      (∀ q ∈ S, dist x p ≤ dist x q) ∧
      dist x p ^ 2 + dist x c.center ^ 2 ≤ c.radius ^ 2 := by
  obtain ⟨p,hp,hnear⟩ := hgeo.1 x
  obtain ⟨v,⟨c,hc,rfl,ht⟩,ha⟩ := angle_from_hull (hgeo.2 x p hp hnear)
  refine ⟨p,hp,c,hc,hnear,?_⟩
  rw [dist_eq_norm, dist_comm x c.center, dist_eq_norm, ← ht, dist_comm p c.center,
    dist_eq_norm]
  have he : x-p+(c.center-x)=c.center-p := by abel
  have hh := norm_add_sq_real (x-p) (c.center-x)
  rw [he] at hh
  linarith

/-- Monotonicity of maximum circumradius under insertion, via actual coverage. -/
theorem max_radius_mono {S T : Set E} (hgeo : VoronoiGeometry S) (hst : S ⊆ T)
    {R : ℝ} (hbound : ∀ c, IsDelaunay S c → c.radius ≤ R) :
    ∀ c, IsDelaunay T c → c.radius ≤ R := by
  intro c hc
  obtain ⟨p,hp,d,hd,_,hangle⟩ := current_circle hgeo c.center
  have h1 := hc.2.1 p (hst hp)
  rw [dist_comm] at h1
  have h2 : c.radius^2 ≤ dist c.center p ^ 2 := (sq_le_sq₀ hc.1.le dist_nonneg).2 h1
  have h3 : c.radius^2 ≤ d.radius^2 := by nlinarith [sq_nonneg (dist c.center d.center)]
  exact ((sq_le_sq₀ hc.1.le hd.1.le).1 h3).trans (hbound d hd)

/-- Source Lemma 3 follows directly from each actual conflicting circle having
an old mesh site on its boundary. -/
theorem conflict_radius_half {S : Set E} {a b : Circle}
    (ha : IsDelaunay S a) (hb : IsDelaunay S b) (h : Conflict a b) :
    a.radius/2 ≤ b.radius := by
  obtain ⟨p,hp,hpb⟩ := touching hb
  have he := ha.2.1 p hp
  have ht := dist_triangle p b.center a.center
  rw [dist_comm b.center a.center] at ht
  linarith [h.2]

lemma path_mono {P : ℕ → Set E} {t : ℝ} (steps : ∀ i, i < 89 → Round (P i) (P (i+1)) t)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 89) : P i ⊆ P j := by
  induction j with
  | zero =>
      have : i=0 := by omega
      subst i
      exact Subset.rfl
  | succ j ih =>
      by_cases he : i = j+1
      · subst i; exact Subset.rfl
      · exact (ih (by omega) (by omega)).trans (steps j (by omega)).included

/-- Full 89-round source-pass theorem for a remaining bad circle.  The only
geometric interface is the standard Voronoi cell/vertex theorem. -/
theorem source_chew_89 (P : ℕ → Set E) (t R : ℝ) (hR : 0 < R)
    (geo : ∀ i, i ≤ 89 → VoronoiGeometry (P i))
    (steps : ∀ i, i < 89 → Round (P i) (P (i+1)) t)
    (bound : ∀ c, IsDelaunay (P 0) c → c.radius ≤ R) :
    ∀ final : Circle, Candidate (P 89) t final → final.radius ≤ 3*R/4 := by
  intro final hf
  by_contra! hlarge
  have choose_each (i : Fin 89) : ∃ d : Circle,
      d ∈ (steps i.val i.isLt).chosen ∧
      3*R/8 ≤ d.radius ∧ dist d.center final.center ≤ 5*R/3 := by
    have hi : i.val ≤ 89 := i.isLt.le
    have hs : P i.val ⊆ P 89 := path_mono steps hi le_rfl
    have hbound := max_radius_mono (geo 0 (by omega)) (path_mono steps (Nat.zero_le i.val) hi) bound
    obtain ⟨p,hp,c,hc,_,ha⟩ := current_circle (geo i.val hi) final.center
    have he := hf.1.2.1 p (hs hp)
    rw [dist_comm] at he
    have hx : 3*R/4 < dist final.center p := hlarge.trans_le he
    have hdist := improved_displacement R (dist final.center p) (dist final.center c.center) c.radius hR hx dist_nonneg hc.1.le (hbound c hc) ha
    have h1 : final.radius^2 ≤ dist final.center p ^ 2 := (sq_le_sq₀ hf.1.1.le dist_nonneg).2 he
    have h2 : final.radius^2 ≤ c.radius^2 := by nlinarith [sq_nonneg (dist final.center c.center)]
    have hgreat := (sq_le_sq₀ hf.1.1.le hc.1.le).1 h2
    have hcan : Candidate (P i.val) t c := ⟨hc,hf.2.trans_le hgreat⟩
    rcases (steps i.val i.isLt).maximal c hcan with hm | ⟨d,hd,hcd⟩
    · refine ⟨c,hm,by linarith,?_⟩
      rw [dist_comm]
      linarith
    · have hd' := (steps i.val i.isLt).allowed d hd
      have hhalf := conflict_radius_half hc hd'.1 hcd
      refine ⟨d,hd,by linarith,?_⟩
      have htri := dist_triangle d.center c.center final.center
      rw [dist_comm d.center c.center, dist_comm c.center final.center] at htri
      linarith [hcd.1,hbound c hc]
  choose d hd using choose_each
  have hpoint (i : Fin 89) : (d i).center ∈ P (i.val+1) :=
    (steps i.val i.isLt).inserted (hd i).1
  refine no_89_centers R hR final.center (fun i => (d i).center) ?_ (fun i => (hd i).2.2) ?_
  · intro i
    have hss : P (i.val+1) ⊆ P 89 := path_mono steps (by omega) le_rfl
    exact hlarge.le.trans (hf.1.2.1 _ (hss (hpoint i)))
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · have hss : P (i.val+1) ⊆ P j.val := path_mono steps (by omega) (by omega)
      have hj := ((steps j.val j.isLt).allowed (d j) (hd j).1).1.2.1 _ (hss (hpoint i))
      exact (hd j).2.1.trans hj
    · have hss : P (j.val+1) ⊆ P i.val := path_mono steps (by omega) (by omega)
      have hi := ((steps i.val i.isLt).allowed (d i) (hd i).1).1.2.1 _ (hss (hpoint j))
      rw [dist_comm]
      exact (hd i).2.1.trans hi

#print axioms source_chew_89
#print axioms current_circle
#print axioms max_radius_mono
#print axioms conflict_radius_half
end Chew89
