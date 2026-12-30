import SpielmanConeSecond
import SpielmanGaussianBoxLower
open Matrix Set MeasureTheory ProbabilityTheory Finset Filter SmoothedGaussian
open scoped NNReal ENNReal Topology RealInnerProductSpace
namespace SmoothedGaussian.ConeBoundary

/-- The first printed event, explicitly excluding all zero witnesses. -/
def nonzeroPrintedEvent (n : ℕ) (ε : ℝ) : Set (Flat n) :=
  {g | (∃ x ∈ (operator n g '' orthant n) ∩ orthant n, x≠0) ∧
    (∃ x ∈ (operator n g '' orthant n) ∩ boundaryNeighborhood (orthant n) ε, x≠0)}

lemma strong_subset_nonzero (n:ℕ) (ε:ℝ) (hε:0≤ε) :
    strongEvent n ⊆ nonzeroPrintedEvent n ε := by
  intro g hg
  obtain ⟨⟨x,hx,hix,hxn⟩,⟨y,hy,hby,hyn⟩⟩:=hg
  exact ⟨⟨operator n g x,⟨⟨x,hx,rfl⟩,interior_subset hix⟩,hxn⟩,
    ⟨operator n g y,⟨⟨y,hy,rfl⟩,⟨operator n g y,hby,by simpa using hε⟩⟩,hyn⟩⟩

theorem nonzero_printed_mass (n:ℕ) (σ ε:ℝ) (hσ:0<σ) (hε:0≤ε) :
    (coneBoxMass n).toReal ≤
      (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real (nonzeroPrintedEvent (n+2) ε) := by
  have h:=measureReal_mono
    (μ:=isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0))
    ((box_subset_strong n σ hσ).trans (strong_subset_nonzero (n+2) ε hε))
  simpa only [Measure.real,coneBox_mass n σ hσ] using h

theorem no_nonzero_tail_fixed (n:ℕ) (σ:ℝ) (hσ:0<σ) :
    ¬ ∃ c k:ℝ,0<c∧0<k∧∀ ε:ℝ,0<ε→
      (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real
        (nonzeroPrintedEvent (n+2) ε)≤c*(ε/σ)^k := by
  rintro ⟨c,k,hc,hk,h⟩
  have hcont : Continuous (fun ε : ℝ => c*(ε/σ)^k) :=
    continuous_const.mul ((continuous_id.div_const σ).rpow_const (fun _ => Or.inr hk.le))
  have he : Tendsto (fun ε : ℝ => c*(ε/σ)^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hx : c*((0:ℝ)/σ)^k = 0 := by simp [Real.zero_rpow hk.ne']
    have hh : Tendsto (fun ε : ℝ => c*(ε/σ)^k) (𝓝[>] (0:ℝ)) (𝓝 (c*((0:ℝ)/σ)^k)) :=
      hcont.continuousAt.continuousWithinAt
    rw [hx] at hh
    exact hh
  have hlt:=he.eventually (Iio_mem_nhds (coneBoxMass_positive n))
  have hp:∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε:=self_mem_nhdsWithin
  obtain ⟨ε,hε,hell⟩:=(hp.and hlt).exists
  exact (not_lt_of_ge ((nonzero_printed_mass n σ ε hσ hε.le).trans (h ε hε))) hell

/-- Positive noise, arbitrarily large square dimensions, full-dimensional
    pointed convex cones, all nonzero witnesses. -/
theorem no_uniform_nonzero_tail :
    ¬ ∃ (n₀ m₀:ℕ) (σ₀ c k₁ k₂ k₃:ℝ),0<σ₀∧0<c∧0<k₃∧
      ∀ n:ℕ,n₀≤n+2→m₀≤n+2→∀ σ:ℝ,0<σ→σ≤σ₀→
        ∀ ε:ℝ,0<ε→
        (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real
          (nonzeroPrintedEvent (n+2) ε)≤c*(n+2:ℝ)^k₁*(n+2:ℝ)^k₂*(ε/σ)^k₃ := by
  rintro ⟨n₀,m₀,σ₀,c,k₁,k₂,k₃,hσ,hc,hk,h⟩
  let n:=max n₀ m₀
  let σ:=σ₀/2
  have hσp:0<σ:=by dsimp [σ];positivity
  have h1:n₀≤n+2:=(le_max_left n₀ m₀).trans (Nat.le_add_right _ _)
  have h2:m₀≤n+2:=(le_max_right n₀ m₀).trans (Nat.le_add_right _ _)
  have hσle:σ≤σ₀:=by dsimp [σ];linarith
  apply no_nonzero_tail_fixed n σ hσp
  exact ⟨c*(n+2:ℝ)^k₁*(n+2:ℝ)^k₂,k₃,by positivity,hk,fun ε he=>h n h1 h2 σ hσp hσle ε he⟩

theorem orthant_gaussian_angle_pos (n:ℕ) :
    0 < (isotropic (ι:=Fin n) 1 (orthant n)).toReal := by
  have h:=isotropic_standard_box_lower (ι:=Fin n) (fun _=>(1:ℝ)) (1/2)
    (by intro a; norm_num) (by norm_num) (by norm_num)
  have hsub:{d:Vec n|∀a,|d a-1|≤1/2}⊆orthant n:=by
    intro d hd i
    have hi:= (abs_le.mp (hd i)).1
    linarith
  have hm:=measureReal_mono (μ:=isotropic (ι:=Fin n) 1) hsub
  exact (pow_pos (mul_pos (by norm_num) gaussianBoxConstant_pos) _).trans_le (h.trans hm)

/-- Gaussian normalized ambient solid angle of the lower-dimensional face
    used in the literal second-conjunct counterexample is exactly zero. -/
theorem face_gaussian_angle_zero (n:ℕ) :
    isotropic (ι:=Fin (n+2)) 1 (face n)=0 := by
  let w:Vec (n+2):=EuclideanSpace.single 0 1
  have hw:‖w‖=1:=by simp [w,EuclideanSpace.norm_single]
  have hcoord (x:Vec (n+2)):normalCoord w x=x 0:=by
    unfold normalCoord
    rw [PiLp.inner_apply]
    change (∑ i : Fin (n+2),w i*x i)=x 0
    simp [w,EuclideanSpace.single_apply,ite_mul]
  have hmap:=normal_coord_gaussian (v:=1) w hw
  have hpre:(normalCoord w)⁻¹' ({0}:Set ℝ)={x:Vec (n+2)|x 0=0}:=by
    ext x;simp [hcoord]
  have hs: MeasurableSet ({0}:Set ℝ):=measurableSet_singleton _
  have hm: isotropic (ι:=Fin (n+2)) 1 {x:Vec (n+2)|x 0=0}=0:=by
    rw [←hpre,←Measure.map_apply (normal_measurable w) hs,hmap]
    letI:NoAtoms (gaussianReal 0 1):=noAtoms_gaussianReal (by norm_num)
    exact measure_singleton _
  exact le_antisymm ((measure_mono (fun x hx=>hx.2)).trans hm.le) bot_le

/-- The literal second conjunct fails with the actual zero ambient solid angle,
    excluding the cone apex, at positive Gaussian noise and arbitrary dimension. -/
theorem no_second_at_actual_angle (n:ℕ) (σ:ℝ) (hσ:0<σ) :
    ¬ ∃ c k:ℝ,0<c∧0<k∧∀ ε:ℝ,0<ε →
      (isotropic (ι:=Fin (n+2) × Fin (n+2)) (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0)).real
        (secondEvent n ε ((isotropic (ι:=Fin (n+2)) 1 (face n)).toReal)) ≤ c*(ε/σ)^k := by
  rw [face_gaussian_angle_zero,ENNReal.toReal_zero]
  exact no_second_cone_tail n σ hσ 0 le_rfl

#print axioms no_uniform_nonzero_tail
#print axioms orthant_gaussian_angle_pos
#print axioms face_gaussian_angle_zero
#print axioms no_second_at_actual_angle
end SmoothedGaussian.ConeBoundary
