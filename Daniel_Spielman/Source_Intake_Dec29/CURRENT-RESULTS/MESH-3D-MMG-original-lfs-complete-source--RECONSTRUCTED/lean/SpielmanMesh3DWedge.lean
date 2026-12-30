import SpielmanMesh3DProtection

noncomputable section
open Finset
namespace Mesh3DProtection

def point3 (x y z : ℝ) : V := WithLp.toLp 2 ![x,y,z]

@[simp] theorem point3_apply0 (x y z : ℝ) : point3 x y z 0=x := rfl
@[simp] theorem point3_apply1 (x y z : ℝ) : point3 x y z 1=y := rfl
@[simp] theorem point3_apply2 (x y z : ℝ) : point3 x y z 2=z := rfl

def face (y s t : ℝ) : Set V :=
  {p | ∃ x u : ℝ, 0≤x ∧ x≤1 ∧ 0≤u ∧ u≤1 ∧ p=point3 x (y+s*u) (t*u)}

/-- A wedge consists of two rectangles sharing one acute edge. The first
wedge extends toward negative y, the second toward positive y, so the
complexes are disjoint at every positive separation. -/
def wedge (y s : ℝ) : Set V := face y s 0 ∪ face y s 1

theorem face_meet (y s : ℝ) (hs : s≠0) :
    face y s 0 ∩ face y s 1 = edge y := by
  ext p
  constructor
  · rintro ⟨⟨x,u,hx,hx1,hu,hu1,hp⟩,⟨x',u',hx',hx1',hu',hu1',hp'⟩⟩
    have hz := congrArg (fun v : V => v 2) (hp.symm.trans hp')
    simp at hz
    have hy := congrArg (fun v : V => v 1) (hp.symm.trans hp')
    simp [←hz] at hy
    have hzero : u=0 := hy.resolve_left hs
    exact ⟨x,hx,hx1,by simpa [hzero,point3,xPoint] using hp⟩
  · rintro ⟨x,hx,hx1,hp⟩
    exact ⟨⟨x,0,hx,hx1,by norm_num,by norm_num,by simpa [point3,xPoint] using hp⟩,
      ⟨x,0,hx,hx1,by norm_num,by norm_num,by simpa [point3,xPoint] using hp⟩⟩

theorem wedge_left {p : V} (hp : p∈wedge 0 (-1)) : p 1≤0 := by
  rcases hp with ⟨x,u,hx,hx1,hu,hu1,hp⟩|⟨x,u,hx,hx1,hu,hu1,hp⟩
  all_goals rw [hp,point3_apply1]; linarith

theorem wedge_right {p : V} {d : ℝ} (hp : p∈wedge d 1) : d≤p 1 := by
  rcases hp with ⟨x,u,hx,hx1,hu,hu1,hp⟩|⟨x,u,hx,hx1,hu,hu1,hp⟩
  all_goals rw [hp,point3_apply1]; linarith

theorem wedges_disjoint {d : ℝ} (hd : 0<d) : Disjoint (wedge 0 (-1)) (wedge d 1) := by
  rw [Set.disjoint_left]
  intro p hl hr
  linarith [wedge_left hl,wedge_right hr]

/-- The two inward vectors perpendicular to the shared edge have dot product
1, and neither lies on the other's line: the angle is strictly acute. -/
theorem acute_directions {s : ℝ} (hs : s=1 ∨ s= -1) :
    (∑ i : Fin 3, point3 0 s 0 i * point3 0 s 1 i)=1 ∧
    (point3 0 s 0) 0=0 ∧ (point3 0 s 1) 0=0 ∧
    (point3 0 s 0) 2=0 ∧ (point3 0 s 1) 2=1 := by
  rcases hs with rfl|rfl <;> norm_num [Fin.sum_univ_three] <;> rfl

/-- At most 12 input vertices: two x endpoints times three cross section
vertices for each wedge. -/
def inputVertices (d : ℝ) : Finset V :=
  Finset.univ.image (fun q : Fin 2 × Fin 2 × Fin 3 =>
    let y := if q.1=0 then 0 else d
    let s := if q.1=0 then -1 else 1
    let u := if q.2.2=0 then 0 else 1
    let z := if q.2.2=2 then 1 else 0
    point3 (q.2.1:ℕ) (y+s*u) z)

theorem input_card (d : ℝ) : (inputVertices d).card≤12 := by
  unfold inputVertices
  exact Finset.card_image_le.trans (by norm_num)

/-- Geometric source-instance lower bound with constant-size vertex set.
The faces meet exactly in the two protected edges, their acute cross
sections are certified above, and the wedges are disjoint. -/
theorem source_protection_lower (C : ℕ) :
    ∃ d>0, (inputVertices d).card≤12 ∧
      Disjoint (wedge 0 (-1)) (wedge d 1) ∧
      face 0 (-1) 0 ∩ face 0 (-1) 1 = edge 0 ∧
      face d 1 0 ∩ face d 1 1 = edge d ∧
      ∀ P : Finset V, ∀ radius : V→ℝ, protective d P radius → C<P.card := by
  obtain ⟨d,hd,h⟩ := no_input_size_cap C
  exact ⟨d,hd,input_card d,wedges_disjoint hd,face_meet 0 (-1) (by norm_num),
    face_meet d 1 (by norm_num),h⟩

/-- Taking N=2^m-1 yields exponential output cardinality relative to the
bit precision of a dyadic separation 2^(-m-2). -/
theorem dyadic_protection_lower (m : ℕ) (P : Finset V) (radius : V→ℝ)
    (hp : protective (1/(4*2^m:ℝ)) P radius) : 2^m≤P.card := by
  have hpos : 0<(2:ℕ)^m := by positivity
  have hN : 2^m-1+1=(2:ℕ)^m := by omega
  have hcast : ((2^m-1:ℕ):ℝ)+1=(2:ℝ)^m := by
    exact_mod_cast hN
  have h := many_centers (2^m-1) P radius (by rw [hcast]; exact hp)
  rwa [hN] at h

#print axioms dyadic_protection_lower
#print axioms face_meet
#print axioms wedges_disjoint
#print axioms acute_directions
#print axioms source_protection_lower
end Mesh3DProtection
