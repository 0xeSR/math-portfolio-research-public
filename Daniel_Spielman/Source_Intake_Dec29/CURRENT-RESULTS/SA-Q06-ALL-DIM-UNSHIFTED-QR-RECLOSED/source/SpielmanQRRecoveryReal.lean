import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace QRRecovery
noncomputable section
structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
 deriving Inhabited

def tr (A:Mat) := A.a+A.d
def det (A:Mat) := A.a*A.d-A.b*A.c
def rowSq (A:Mat) := A.a^2+A.c^2
def frobSq (A:Mat) := A.a^2+A.b^2+A.c^2+A.d^2
def step (A:Mat) : Mat := ⟨tr A-A.a*det A/rowSq A,
  (A.a^2*A.c-A.a^2*A.b+A.c^3-A.a*A.c*A.d)/rowSq A,
  -A.c*det A/rowSq A,A.a*det A/rowSq A⟩

theorem rowSq_pos (A:Mat) (hc:0<A.c) : 0<rowSq A := by
  unfold rowSq; positivity

theorem step_invariants (A:Mat) (hr:rowSq A≠0) :
    tr (step A)=tr A ∧ det (step A)=det A ∧ frobSq (step A)=frobSq A ∧
    rowSq A*rowSq (step A)=((-det A)+tr A*A.a)^2+(tr A*A.c)^2 := by
  have h : A.a^2+A.c^2≠0 := hr
  constructor
  · simp [step,tr]
  constructor
  · simp only [step, det, tr, rowSq]; field_simp; ring
  constructor
  · simp only [step,frobSq,det,tr,rowSq]; field_simp; ring
  · simp only [step,rowSq,det,tr]; field_simp; ring

theorem step_positive (A:Mat) (hc:0<A.c) (hd:det A<0) : 0<(step A).c := by
  change 0< -A.c*det A/rowSq A
  exact div_pos (by nlinarith) (rowSq_pos A hc)

def orbit (A:Mat) : ℕ→Mat
 | 0 => A
 | n+1 => step (orbit A n)

theorem orbit_invariants (A:Mat) (hc:0<A.c) (hd:det A<0) (n:ℕ) :
    0<(orbit A n).c ∧ tr (orbit A n)=tr A ∧ det (orbit A n)=det A ∧
    frobSq (orbit A n)=frobSq A := by
  induction n with
  | zero => exact ⟨hc,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hp,ht,he,hf⟩ := ih
    obtain ⟨ht',he',hf',_⟩ := step_invariants (orbit A n) (ne_of_gt (rowSq_pos _ hp))
    exact ⟨step_positive _ hp (he ▸ hd),ht'.trans ht,he'.trans he,hf'.trans hf⟩

theorem row_le_frob (A:Mat) : rowSq A≤frobSq A := by
  unfold rowSq frobSq; nlinarith [sq_nonneg A.b,sq_nonneg A.d]

theorem step_lower (A:Mat) (hc:0<A.c) (hd:det A≤ -(1/2)) (hf:frobSq A≤4) :
    A.c/8 ≤ (step A).c := by
  change A.c/8 ≤ -A.c*det A/rowSq A
  apply (le_div_iff₀ (rowSq_pos A hc)).2
  have hr := (row_le_frob A).trans hf
  nlinarith [mul_nonneg hc.le (show 0≤4-rowSq A by linarith),mul_nonneg hc.le (show 0≤ -det A-1/2 by linarith)]

theorem two_step_exact (A:Mat) (hc:0<A.c) (hd:det A<0) :
    (step (step A)).c*((-det A+tr A*A.a)^2+(tr A*A.c)^2) = (-det A)^2*A.c := by
  have hr := rowSq_pos A hc
  have hp := step_positive A hc hd
  obtain ⟨_,hdet,_,he⟩ := step_invariants A (ne_of_gt hr)
  rw [←he]
  change (- (step A).c*det (step A)/rowSq (step A))*(rowSq A*rowSq (step A))=_
  rw [hdet]
  change ((-(-A.c*det A/rowSq A)*det A)/rowSq (step A))*(rowSq A*rowSq (step A))=_
  field_simp [ne_of_gt hr,ne_of_gt (rowSq_pos _ hp)]

theorem two_step_lower (A:Mat) (hc:0<A.c) (hd:det A≤ -(1/2)) (hf:frobSq A≤4)
    (ht:|tr A|≤1/8) : A.c*(1-8*|tr A|)≤(step (step A)).c := by
  have hneg : det A<0 := by linarith
  have he := two_step_exact A hc hneg
  have ha : |A.a|≤2 := by
    have hh : A.a^2≤4 := by unfold frobSq at hf; nlinarith [sq_nonneg A.b,sq_nonneg A.c,sq_nonneg A.d]
    rw [←sq_abs A.a] at hh; nlinarith [abs_nonneg A.a]
  have hr := (row_le_frob A).trans hf
  have hat : tr A*A.a≤2*|tr A| := calc
    _ ≤ |tr A*A.a| := le_abs_self _
    _ = |tr A| * |A.a| := abs_mul _ _
    _ ≤ |tr A| *2 := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = _ := by ring
  have hh : 0≤ -det A := by linarith
  have hs : 0≤|tr A| := abs_nonneg _
  have hsq : (-det A+tr A*A.a)^2+(tr A*A.c)^2 ≤ (-det A)^2*(1+4*|tr A|)^2 := by
    have h1 : 0≤ (-det A)*(2*|tr A|-tr A*A.a) := mul_nonneg hh (by linarith)
    have h2 : 0≤ (tr A)^2*(4-rowSq A) := mul_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0≤ (-det A-1/2)*|tr A| := mul_nonneg (by linarith) hs
    have h4 : 0≤ ((-det A)^2*16-4)*|tr A|^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    have h5 : 0≤ (-det A)*((-det A)*8-4)*|tr A| := mul_nonneg (mul_nonneg hh (by linarith)) hs
    have habs : |tr A|^2=(tr A)^2 := sq_abs _
    unfold rowSq at h2
    rw [←habs] at h2
    have h2' : 0≤4*|tr A|^2-(tr A*A.a)^2-(tr A*A.c)^2 := by rw [habs]; rw [habs] at h2; nlinarith only [h2]
    nlinarith only [h1,h2',h4,h5]
  have hfac : 0≤1-8*|tr A| := by linarith
  have hfactor : (1-8*|tr A|)*(1+4*|tr A|)^2≤1 := by
    have hh := mul_nonneg (sq_nonneg (|tr A|)) (show 0≤48+128*|tr A| by positivity)
    nlinarith only [hh]
  have hspos : 0<(-det A+tr A*A.a)^2+(tr A*A.c)^2 := by
    rw [←(step_invariants A (ne_of_gt (rowSq_pos A hc))).2.2.2]
    exact mul_pos (rowSq_pos A hc) (rowSq_pos _ (step_positive _ hc hneg))
  apply le_of_mul_le_mul_right ?_ hspos
  rw [he]
  calc
    A.c*(1-8*|tr A|)*((-det A+tr A*A.a)^2+(tr A*A.c)^2)
        ≤ A.c*(1-8*|tr A|)*((-det A)^2*(1+4*|tr A|)^2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le hfac)
    _ = A.c*(-det A)^2*((1-8*|tr A|)*(1+4*|tr A|)^2) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hfactor (mul_nonneg hc.le (sq_nonneg (-det A)))
      nlinarith only [h]

theorem even_orbit_lower (A:Mat) (hc:0<A.c) (hd:det A≤ -(1/2)) (hf:frobSq A≤4)
    (ht:|tr A|≤1/8) (k:ℕ) : A.c*(1-8*k*|tr A|)≤(orbit A (2*k)).c := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have hneg : det A<0 := by linarith
    obtain ⟨hp,hh,he,hf'⟩ := orbit_invariants A hc hneg (2*k)
    have htwo := two_step_lower (orbit A (2*k)) hp (he.symm ▸ hd) (hf'.symm ▸ hf) (hh.symm ▸ ht)
    rw [hh] at htwo
    have hfac : 0≤1-8*|tr A| := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih hfac
    have hquad : 0≤64*A.c*(k:ℝ)*|tr A|^2 := by positivity
    have hindex : 2*(k+1)=2*k+1+1 := by omega
    rw [hindex]
    change _ ≤ (step (step (orbit A (2*k)))).c
    push_cast
    nlinarith only [htwo,hmul,hquad]

theorem slow_orbit (A:Mat) (hc:1≤A.c) (hd:det A≤ -(1/2)) (hf:frobSq A≤4)
    (N:ℕ) (ht:|tr A|≤1/(16*(N+1:ℝ))) :
      ∀ j≤N, (1/256:ℝ)<(orbit A j).c := by
  intro j hj
  have hc' : 0<A.c := by linarith
  have hd' : det A<0 := by linarith
  have hn : 0<(N+1:ℝ) := by positivity
  have htr : |tr A|≤1/8 := by
    have h := (le_div_iff₀ (by positivity : 0<16*(N+1:ℝ))).1 ht
    nlinarith [mul_nonneg (abs_nonneg (tr A)) (Nat.cast_nonneg (α:=ℝ) N)]
  let k := j/2
  have hk : k≤N := by dsimp [k]; omega
  have hks : (k:ℝ)≤N := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_right hks (abs_nonneg (tr A))
  have h := (le_div_iff₀ (by positivity :0<16*(N+1:ℝ))).1 ht
  have hh : (1/2:ℝ)≤1-8*k*|tr A| := by
    nlinarith [abs_nonneg (tr A),hmul,h]
  have he := even_orbit_lower A hc' hd hf htr k
  have hlow : (1/2:ℝ)≤(orbit A (2*k)).c := by
    have h := mul_le_mul hc hh (by positivity : 0≤(1/2:ℝ)) (by linarith)
    nlinarith only [h,he]
  have hjcases : j=2*k ∨ j=2*k+1 := by dsimp [k]; omega
  rcases hjcases with hje|hjo
  · rw [hje]; linarith
  · rw [hjo]; change _<(step (orbit A (2*k))).c
    obtain ⟨hp,hh,he,hf'⟩ := orbit_invariants A hc' hd' (2*k)
    have hst := step_lower _ hp (he.symm ▸ hd) (hf'.symm ▸ hf)
    linarith

#print axioms slow_orbit
end
end QRRecovery
