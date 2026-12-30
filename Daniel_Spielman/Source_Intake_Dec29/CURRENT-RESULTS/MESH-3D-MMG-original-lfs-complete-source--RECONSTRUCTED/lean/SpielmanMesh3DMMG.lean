import SpielmanMesh3DWedge

noncomputable section
open Finset BigOperators
namespace Mesh3DProtection.MMG

def tri (z : ℝ) : Set V :=
  {p | ∃ x y : ℝ, 0≤x ∧ 0≤y ∧ x+y≤1 ∧ p=point3 x y z}

def boundaryTri (z : ℝ) : Set V :=
  {p | ∃ x y : ℝ, 0≤x ∧ 0≤y ∧ x+y≤1 ∧
    (x=0 ∨ y=0 ∨ x+y=1) ∧ p=point3 x y z}

def buffer (d : ℝ) (p : V) : Prop :=
  ∃ q∈boundaryTri 0, ‖p-q‖≤d

theorem triangles_disjoint {d : ℝ} (hd : 0<d) : Disjoint (tri 0) (tri d) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨x,y,_,_,_,hp⟩ := hp
  obtain ⟨x',y',_,_,_,hq⟩ := hq
  have h := congrArg (fun p : V => p 2) (hp.symm.trans hq)
  simp at h
  linarith

def twoTriVertices (d : ℝ) : Finset V :=
  {point3 0 0 0,point3 1 0 0,point3 0 1 0,
   point3 0 0 d,point3 1 0 d,point3 0 1 d}

theorem twoTri_card (d : ℝ) : (twoTriVertices d).card≤6 := by
  unfold twoTriVertices
  have h0 := Finset.card_insert_le (a := point3 0 0 0) (s := {point3 1 0 0,point3 0 1 0,point3 0 0 d,point3 1 0 d,point3 0 1 d})
  have h1 := Finset.card_insert_le (a := point3 1 0 0) (s := {point3 0 1 0,point3 0 0 d,point3 1 0 d,point3 0 1 d})
  have h2 := Finset.card_insert_le (a := point3 0 1 0) (s := {point3 0 0 d,point3 1 0 d,point3 0 1 d})
  have h3 := Finset.card_insert_le (a := point3 0 0 d) (s := {point3 1 0 d,point3 0 1 d})
  have h4 := Finset.card_insert_le (a := point3 1 0 d) (s := {point3 0 1 d})
  simp only [Finset.card_singleton] at h4
  omega

theorem sample_outside {x d : ℝ} (hx : 1/4≤x) (hx1 : x≤1/2) (hd : d<1/8) :
    point3 x (1/4) 0∈tri 0 ∧ ¬buffer d (point3 x (1/4) 0) := by
  refine ⟨⟨x,1/4,by linarith,by norm_num,by linarith,rfl⟩,?_⟩
  rintro ⟨q,⟨a,b,ha,hb,hab,hbd,hq⟩,hdist⟩
  have hx' := PiLp.norm_apply_le (point3 x (1/4) 0-q) 0
  have hy' := PiLp.norm_apply_le (point3 x (1/4) 0-q) 1
  rw [hq] at hx' hy'
  change ‖x-a‖≤_ at hx'
  change ‖(1/4-b:ℝ)‖≤_ at hy'
  rw [hq] at hdist
  rw [Real.norm_eq_abs] at hx' hy'
  have hx'' := abs_le.mp (hx'.trans hdist)
  have hy'' := abs_le.mp (hy'.trans hdist)
  rcases hbd with h|h|h <;> linarith

/-- Necessary mesh-output condition of MMG §§3.1–3.2: all unprotected
points of a given face belong to a triangle of radius at most the prescribed
spacing cap. We enlarge the actual buffer to a full d-neighborhood of
every original face-boundary segment, and enlarge Chew's actual radius cap
to d. -/
def coverSmall (d : ℝ) (P : Finset V) : Prop :=
  ∀ p∈tri 0, ¬buffer d p →
    ∃ (v : Fin 3→V) (a : Fin 3→ℝ) (c : V) (r : ℝ),
      (∀ i,v i∈P) ∧ (∀ i,0≤a i) ∧ (∑ i,a i=1) ∧
      (∑ i,a i*v i 0=p 0) ∧ (∀ i,‖v i-c‖=r) ∧ r≤d

theorem covering_vertex {p : V} {d : ℝ} {P : Finset V} (hp : coverSmall d P)
    (ht : p∈tri 0) (hbuf : ¬buffer d p) :
    ∃ w∈P, |w 0-p 0|≤2*d := by
  obtain ⟨v,a,c,r,hv,ha,hsum,hmean,hcirc,hr⟩ := hp p ht hbuf
  have hdist (i : Fin 3) : |v i 0-c 0|≤r := by
    have h := PiLp.norm_apply_le (v i-c) 0
    simpa [Real.norm_eq_abs,hcirc i] using h
  have havg : |p 0-c 0|≤r := by
    apply abs_le.mpr
    constructor
    · have h := Finset.sum_le_sum (fun (i : Fin 3) (_ : i∈Finset.univ) =>
        mul_le_mul_of_nonneg_left ((abs_le.mp (hdist i)).1) (ha i))
      simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hsum,one_mul,hmean] at h
      linarith
    · have h := Finset.sum_le_sum (fun (i : Fin 3) (_ : i∈Finset.univ) =>
        mul_le_mul_of_nonneg_left ((abs_le.mp (hdist i)).2) (ha i))
      simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hsum,one_mul,hmean] at h
      linarith
  refine ⟨v 0,hv 0,?_⟩
  apply abs_le.mpr
  have h0 := abs_le.mp (hdist 0)
  have h1 := abs_le.mp havg
  constructor <;> linarith

theorem many_MMG_vertices (N : ℕ) (P : Finset V)
    (hp : coverSmall (1/(64*(N+1:ℝ))) P) : N+1≤P.card := by
  let d : ℝ := 1/(64*(N+1:ℝ))
  have hd : 0<d := by dsimp [d]; positivity
  have hd8 : d<1/8 := by
    dsimp [d]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  let x (i : Fin (N+1)) : ℝ := 1/4 + (i:ℕ)/(4*(N+1:ℝ))
  let p (i : Fin (N+1)) : V := point3 (x i) (1/4) 0
  have hx (i : Fin (N+1)) : 1/4≤x i ∧ x i≤1/2 := by
    constructor
    · dsimp [x]
      linarith [show 0≤(i:ℕ)/(4*(N+1:ℝ)) by positivity]
    · dsimp [x]
      have h : (i:ℕ)≤(N+1) := i.isLt.le
      have h' : (i:ℕ)/(4*(N+1:ℝ))≤1/4 := by
        apply (div_le_iff₀ (by positivity)).2
        push_cast at *
        linarith [show ((i:ℕ):ℝ)≤N+1 by exact_mod_cast h]
      linarith
  choose w hw hdist using fun i => covering_vertex hp
    (sample_outside (hx i).1 (hx i).2 hd8).1
    (sample_outside (hx i).1 (hx i).2 hd8).2
  let f (i : Fin (N+1)) : {w // w∈P} := ⟨w i,hw i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : w i=w j := congrArg Subtype.val hij
    have hi := abs_le.mp (hdist i)
    have hj := abs_le.mp (hdist j)
    rw [←heq] at hj
    change - (2*d)≤ w i 0-x i ∧ w i 0-x i≤2*d at hi
    change - (2*d)≤ w i 0-x j ∧ w i 0-x j≤2*d at hj
    have hsmall : |x i-x j|≤4*d := by
      exact abs_le.mpr ⟨by linarith [hi.1,hi.2,hj.1,hj.2],by linarith [hi.1,hi.2,hj.1,hj.2]⟩
    by_contra hne
    have hdiff : 1≤|((i:ℕ):ℝ)-((j:ℕ):ℝ)| := by
      rcases lt_or_gt_of_ne (show (i:ℕ)≠(j:ℕ) from fun h => hne (Fin.ext h)) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le : ((i:ℕ):ℝ)≤((j:ℕ):ℝ)))]
        have hr : ((i:ℕ):ℝ)+1≤((j:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le : ((j:ℕ):ℝ)≤((i:ℕ):ℝ)))]
        have hr : ((j:ℕ):ℝ)+1≤((i:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
    dsimp [x] at hsmall
    rw [add_sub_add_left_eq_sub,←sub_div,abs_div,abs_of_pos (by positivity : 0<4*(N+1:ℝ))] at hsmall
    have hh := div_le_div_of_nonneg_right hdiff (by positivity : 0≤4*(N+1:ℝ))
    have hbad := hh.trans hsmall
    dsimp [d] at hbad
    field_simp at hbad
    linarith
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf

#print axioms triangles_disjoint
#print axioms sample_outside
#print axioms covering_vertex
#print axioms many_MMG_vertices
end Mesh3DProtection.MMG
