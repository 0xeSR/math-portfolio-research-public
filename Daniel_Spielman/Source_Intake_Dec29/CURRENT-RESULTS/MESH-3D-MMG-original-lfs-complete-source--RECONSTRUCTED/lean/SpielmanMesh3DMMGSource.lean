import SpielmanMesh3DMMG

noncomputable section
open Finset BigOperators
namespace Mesh3DProtection.MMG

theorem vertex_sep {d : ℝ} (hd : 0≤d) :
    ‖point3 0 0 d-point3 0 0 0‖=d := by
  have h : point3 0 0 d-point3 0 0 0=EuclideanSpace.single 2 d := by
    ext i
    fin_cases i <;> simp [point3,EuclideanSpace.single_apply]
  rw [h,EuclideanSpace.norm_single,Real.norm_of_nonneg hd]

/-- A version of the necessary local covering condition which separates the
source buffer and Chew triangle-radius caps. -/
def chewOutput (b h : ℝ) (P : Finset V) : Prop :=
  ∀ p∈tri 0, ¬buffer b p →
    ∃ (v : Fin 3→V) (a : Fin 3→ℝ) (c : V) (r : ℝ),
      (∀ i,v i∈P) ∧ (∀ i,0≤a i) ∧ (∑ i,a i=1) ∧
      (∑ i,a i*v i 0=p 0) ∧ (∀ i,‖v i-c‖=r) ∧ r≤h

theorem cover_from_caps {d b h : ℝ} {P : Finset V}
    (hb : b≤d) (hh : h≤d) (hp : chewOutput b h P) : coverSmall d P := by
  intro p ht hbuf
  have hbuf' : ¬buffer b p := by
    rintro ⟨q,hq,hd⟩
    exact hbuf ⟨q,hq,hd.trans hb⟩
  obtain ⟨v,a,c,r,hv,ha,hsum,hmean,hcirc,hr⟩ := hp p ht hbuf'
  exact ⟨v,a,c,r,hv,ha,hsum,hmean,hcirc,hr.trans hh⟩

/-- Source §3.2: global nonincident feature distance δ is bounded by the
actual separation of the two distinct input vertices; vertex-protection
radius δ/3, and edge- and Chew-spacing caps bounded by that radius.
Output covers every point outside the buffer with a triangle of Chew's cap. -/
theorem MMG_actual_source (m : ℕ) (P : Finset V) (δ b h : ℝ)
    (hδ : δ≤‖point3 0 0 (1/(64*2^m:ℝ))-point3 0 0 0‖)
    (hb : b≤δ/3) (hh : h≤δ/3) (hp : chewOutput b h P) : 2^m≤P.card := by
  have hpos : 0<(2:ℕ)^m := by positivity
  have hN : 2^m-1+1=(2:ℕ)^m := by omega
  have hcast : ((2^m-1:ℕ):ℝ)+1=(2:ℝ)^m := by exact_mod_cast hN
  let d : ℝ := 1/(64*2^m)
  have hd : 0≤d := by dsimp [d]; positivity
  rw [vertex_sep hd] at hδ
  have hc := cover_from_caps (d:=d) (by linarith : b≤d) (by linarith : h≤d) hp
  have hcount := many_MMG_vertices (2^m-1) P (by rw [hcast]; exact hc)
  rwa [hN] at hcount

/-- Actual two-triangle input family; the buffer cap is the larger of the
vertex and edge protectors, and the Chew cap is bounded by the spacing h.
This packages the fixed combinatorial input geometry and output theorem. -/
theorem MMG_concrete_input (m : ℕ) :
    let d : ℝ := 1/(64*2^m)
    (twoTriVertices d).card≤6 ∧ Disjoint (tri 0) (tri d) ∧
    ∀ P : Finset V, ∀ δ de h h' h'' : ℝ,
      δ≤‖point3 0 0 d-point3 0 0 0‖ →
      de≤δ/3 → h≤δ/3 → h'≤h → h''≤h' →
      chewOutput (max (δ/3) de) h'' P → 2^m≤P.card := by
  dsimp
  refine ⟨twoTri_card _,triangles_disjoint (by positivity),?_⟩
  intro P δ de h h' h'' hδ hde hh hh' hh'' hp
  exact MMG_actual_source m P δ _ _ hδ (max_le le_rfl hde)
    (hh''.trans (hh'.trans hh)) hp

#print axioms MMG_concrete_input
#print axioms vertex_sep
#print axioms cover_from_caps
#print axioms MMG_actual_source
end Mesh3DProtection.MMG
