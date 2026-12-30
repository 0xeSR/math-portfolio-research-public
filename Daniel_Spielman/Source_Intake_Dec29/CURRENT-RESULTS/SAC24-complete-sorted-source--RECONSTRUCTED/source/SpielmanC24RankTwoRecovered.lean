import SpielmanDiagonalGapFinal
import Mathlib.Tactic
open Matrix MeasureTheory ProbabilityTheory Finset Set
open scoped InnerProductSpace NNReal ENNReal
namespace C24Recovered
open SmoothedGaussian DiagonalGap

noncomputable def axis {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) : E ι :=
  WithLp.toLp 2 (fun q:ι=>if q=p then (1:ℝ) else 0)

lemma axis_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι) : ‖axis p‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [axis]

def orientedPair {N : ℕ} (u : W N) (i j : Fin N) (b : Bool) (η : ℝ) : Prop :=
  η≤u i ∧ η ≤ (if b then u j else -u j)

lemma oriented_cross_large {N : ℕ} (i j : Fin N) (u w : W N) (b : Bool) {η : ℝ} (hη : 0<η)
    (hu : orientedPair u i j b η) (hw : orientedPair w i j b η) :
    2*η^2≤|u i*w j+u j*w i| := by
  rcases b with _|_
  · obtain ⟨hu1,hu2⟩ := hu
    obtain ⟨hw1,hw2⟩ := hw
    change η≤-u j at hu2
    change η≤-w j at hw2
    have h1 := mul_le_mul hu1 hw2 hη.le (hη.le.trans hu1)
    have h2 := mul_le_mul hu2 hw1 hη.le (hη.le.trans hu2)
    have hh : u i*w j+u j*w i ≤ -2*η^2 := by nlinarith
    rw [abs_of_nonpos (by nlinarith)]
    linarith
  · obtain ⟨hu1,hu2⟩ := hu
    obtain ⟨hw1,hw2⟩ := hw
    change η≤u j at hu2
    change η≤w j at hw2
    have h1 := mul_le_mul hu1 hw2 hη.le (hη.le.trans hu1)
    have h2 := mul_le_mul hu2 hw1 hη.le (hη.le.trans hu2)
    have hh : 2*η^2 ≤ u i*w j+u j*w i := by nlinarith
    rw [abs_of_nonneg (by nlinarith)]
    exact hh

lemma rank_two_variation {N : ℕ} (A : W N→L[ℝ]W N)
    (hA : ∀u v,⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ) (i j : Fin N) (u w : W N) (t s l k : ℝ)
    (hu : A u+(t*u j)•basisVec i+(t*u i)•basisVec j=l•u)
    (hw : A w+(s*w j)•basisVec i+(s*w i)•basisVec j=k•w) :
    (t-s)*(u i*w j+u j*w i)=(l-k)*⟪u,w⟫_ℝ := by
  have h1 := congrArg (fun x:W N=>⟪x,w⟫_ℝ) hu
  have h2 := congrArg (fun x:W N=>⟪u,x⟫_ℝ) hw
  simp only [inner_add_left,real_inner_smul_left,inner_basis_left] at h1
  simp only [inner_add_right,real_inner_smul_right,inner_basis_right] at h2
  rw [hA u w] at h1
  nlinarith

theorem rank_two_diameter {N : ℕ} (A : W N→L[ℝ]W N) (hA : ∀u v,⟪A u,v⟫_ℝ=⟪u,A v⟫_ℝ)
    (i j : Fin N) (b : Bool) (u w : W N) (t s l k ν eps η : ℝ) (hη : 0<η) (heps : 0≤eps)
    (hu : ‖u‖=1) (hw : ‖w‖=1) (hpair : orientedPair u i j b η) (hpair' : orientedPair w i j b η)
    (hl : |l-ν|≤eps) (hk : |k-ν|≤eps)
    (heu : A u+(t*u j)•basisVec i+(t*u i)•basisVec j=l•u)
    (hew : A w+(s*w j)•basisVec i+(s*w i)•basisVec j=k•w) : |t-s|≤eps/η^2 := by
  have hv := rank_two_variation A hA i j u w t s l k heu hew
  have ha := congrArg abs hv
  simp only [abs_mul] at ha
  have hgap : |l-k|≤2*eps := by
    calc
      |l-k|=|(l-ν)-(k-ν)| := by congr 1;ring
      _≤|l-ν|+|k-ν|:=abs_sub _ _
      _≤_:=by linarith
  have hi := abs_real_inner_le_norm u w
  rw [hu,hw,one_mul] at hi
  have hprod : |t-s| * |u i*w j+u j*w i| ≤2*eps := by
    rw [ha]
    simpa using mul_le_mul hgap hi (abs_nonneg _) (by positivity : 0≤2*eps)
  have hlow := mul_le_mul_of_nonneg_left (oriented_cross_large i j u w b hη hpair hpair') (abs_nonneg (t-s))
  apply (le_div_iff₀ (by positivity : 0<η^2)).mpr
  nlinarith only [hprod,hlow]

-- Scalar witnesses with a fixed sign sector and fixed minor eigenvalue.
def edgeScalar {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : E ι→Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (g:E ι) (q:ι) (i j:Fin (N+1))
    (b:Bool) (ν eps η:ℝ) : Set ℝ :=
  {t | ∃ l : ℝ, ∃u : W (N+1),‖u‖=1 ∧ orientedPair u i j b η ∧ |l-ν|≤eps ∧
    applyMat (F (g+t•axis q)) u=l•u}

def edgeWitness {ι : Type*} [Fintype ι] {N : ℕ}
    (F : E ι→Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (i j:Fin (N+1)) (b:Bool) (eps η:ℝ) : Set (E ι) :=
  {g|∃ l ν : ℝ, ∃u:W (N+1),∃w:W N,‖u‖=1 ∧ ‖w‖=1 ∧ orientedPair u i j b η ∧ |l-ν|≤eps ∧
    applyMat (F g) u=l•u ∧ applyMat (minor (F g) i) w=ν•w}

lemma edge_fiber_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F:E ι→Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hF:∀g,(F g).IsHermitian)
    (q:ι) (i j:Fin (N+1)) (b:Bool) (eps η:ℝ) (g:E ι)
    (hminor:∀t:ℝ,minor (F (g+t•axis q)) i=minor (F g) i) :
    {t | g+t•axis q∈edgeWitness F i j b eps η} ⊆
    ⋃ k:Fin N,edgeScalar F g q i j b (((hF g).submatrix i.succAbove).eigenvalues k) eps η := by
  intro t ht
  obtain ⟨l,ν,u,w,hu,hw,hpair,hgap,heu,hew⟩:=ht
  rw [hminor] at hew
  let hB := (hF g).submatrix i.succAbove
  have hw0:w≠0:=by intro hz;simp [hz] at hw
  have hr:‖applyMat (minor (F g) i) w-ν•w‖≤0*‖w‖:=by rw [hew,sub_self,norm_zero,zero_mul]
  obtain ⟨k,hk⟩:=approximate_eigen_near hB w hw0 ν 0 le_rfl hr
  have heq:hB.eigenvalues k=ν:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hk (abs_nonneg _)))
  refine mem_iUnion.mpr ⟨k,l,u,hu,hpair,?_,heu⟩
  change |l-hB.eigenvalues k|≤eps
  rwa [heq]

theorem edge_witness_probability {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F:E ι→Matrix (Fin (N+1)) (Fin (N+1)) ℝ) (hF:∀g,(F g).IsHermitian)
    (q:ι) (i j:Fin (N+1)) (b:Bool) (eps η:ℝ) (heps:0≤eps) (hη:0<η)
    (v:ℝ≥0) (hv:v≠0) (hmeas:MeasurableSet (edgeWitness F i j b eps η))
    (hminor:∀(g:E ι) (t:ℝ),minor (F (g+t•axis q)) i=minor (F g) i)
    (hact:∀(g:E ι) (t:ℝ) (u:W (N+1)),applyMat (F (g+t•axis q)) u=applyMat (F g) u+(t*u j)•basisVec i+(t*u i)•basisVec j) :
    isotropic v (edgeWitness F i j b eps η) ≤ (N:ℝ≥0∞)*
      (ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*(eps/η^2))) := by
  apply coordinate_fiber_bound v (axis q) (axis_norm q) _ hmeas
  intro g
  apply (measure_mono (edge_fiber_subset F hF q i j b eps η g (hminor g))).trans
  calc
    _≤∑k:Fin N,gaussianReal 0 v (edgeScalar F g q i j b (((hF g).submatrix i.succAbove).eigenvalues k) eps η):=measure_iUnion_fintype_le _ _
    _≤∑_k:Fin N,ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*(eps/η^2)):=by
      apply sum_le_sum
      intro k _
      apply scalar_diameter_measure 0 hv _ (by positivity)
      intro t ht s hs
      obtain ⟨l,u,hu,hup,hl,heu⟩:=ht
      obtain ⟨r,w,hw,hwp,hr,hew⟩:=hs
      rw [hact] at heu hew
      exact rank_two_diameter (applyMat (F g)) (applyMat_symmetric (hF g)) i j b u w t s l r _ eps η hη heps hu hw hup hwp hl hr heu hew
    _=_:=by simp [nsmul_eq_mul]

#print axioms rank_two_diameter
#print axioms edge_witness_probability
end C24Recovered
