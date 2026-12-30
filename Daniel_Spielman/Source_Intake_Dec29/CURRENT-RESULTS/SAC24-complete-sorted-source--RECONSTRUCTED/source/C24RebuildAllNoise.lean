import SpielmanC24SmallNoiseTheoremRecovered
open Matrix MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal InnerProductSpace
namespace C24Recovered
open SmoothedGaussian DiagonalGap
lemma relative_gap_cover_all (m n:ℕ) (hEmb:EmbeddingValid m n) (A:Matrix (Fin m) (Fin n) ℝ)
    (hF:(∑i,∑j,(A i j)^2)≤1)(rho:ℝ)(hR:1≤rho)(x:ℝ)(hx:1<x) :
    relativeSingularGap A x ⊆
      (⋃q:((Fin m×Fin n)×Bool), edgeWitness (dFamily A) (L q.1.1) (R q.1.2) q.2
       (2*(m+n+1:ℝ)^2*rho/Real.sqrt x) (1/(2*(m+n+1:ℝ)))) ∪
      {g:FlatRect m n|∃q:Fin m×Fin n,rho*Real.sqrt x≤|g q|} := by
  intro g hg
  by_cases hlarge:∃q:Fin m×Fin n,rho*Real.sqrt x≤|g q|
  · exact Or.inr hlarge
  left
  obtain ⟨a,b,hab,ha,hale,hgap⟩:=hg
  let B:=perturbRect A g
  have hb:0<singular B b:=ha.trans_le hale
  obtain ⟨u,w,hu,hw,huw,heu,hew,q,hqi,hqj⟩:=hEmb B a b hab ha hb
  let D:ℝ:=m+n+1
  let r:=Real.sqrt x
  let eps:=2*D^2*rho/r
  let η:=1/(2*D)
  have hr:0<r:=Real.sqrt_pos.2 (by linarith)
  have hr1:1≤r:=by dsimp [r];rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt hx.le
  have hrs:r^2=x:=Real.sq_sqrt (by linarith)
  have hD:0<D:=by dsimp [D];positivity
  have hη:0<η:=by dsimp [η];positivity
  have hRpos:0<rho:=by linarith
  have hRr:1≤rho*r:=by nlinarith [mul_le_mul hR hr1 zero_le_one hRpos.le]
  have hentry:∀i j,|B i j|≤2*rho*r:=by
    intro i j
    have hA:=rectangular_entry_bound A hF i j
    have hg':|g (i,j)|<rho*r:=lt_of_not_ge (fun hh=>hlarge ⟨(i,j),hh⟩)
    exact (abs_add_le _ _).trans (by linarith)
  have hval:=eigenvalue_entry_bound (Nat.succ_pos (m+n)) (dilation B) (2*rho*r) (by positivity)
    (dilation_entry_bound B (2*rho*r) (by positivity) hentry) u hu (singular B a) heu
  rw [abs_of_pos ha] at hval
  have hs:singular B a≤2*D^2*rho*r:=by dsimp [D];push_cast at hval;linarith
  have hrel: |singular B b-singular B a|≤eps:=by
    rw [abs_of_nonneg (sub_nonneg.mpr hale)]
    calc
      _≤singular B a/x:=hgap
      _≤(2*D^2*rho*r)/x:=div_le_div_of_nonneg_right hs (by linarith)
      _=eps:=by dsimp [eps]; rw [←hrs]; field_simp <;> ring
  have hui:u (L q.1)≠0:=by intro h;rw [h,abs_zero] at hqi;exact (not_le_of_gt hη) hqi
  let hDmat:=dilation_symmetric B
  obtain ⟨k,hk⟩:=nearby_minor_eigenvalue hDmat (L q.1) u w hu hw huw hui _ _ eps (by positivity) hrel heu hew
  let hM:=hDmat.submatrix (L q.1).succAbove
  obtain ⟨sg,u',hu',hp,hEu'⟩:=orient_eigen (dilation B) (L q.1) (R q.2) u (singular B a) η hη hu heu hqi hqj
  refine mem_iUnion.mpr ⟨(q,sg),singular B a,hM.eigenvalues k,u',hM.eigenvectorBasis k,
    hu',hM.eigenvectorBasis.orthonormal.1 k,hp,?_,hEu',eigen_apply hM k⟩
  rw [abs_sub_comm]
  exact hk

-- Actual probability statement with explicit polynomial constants in total dimension.
theorem all_noise_from_embedding (m n:ℕ) (hEmb:EmbeddingValid m n) (A:Matrix (Fin m) (Fin n) ℝ)
    (hF:(∑i,∑j,(A i j)^2)≤1)(σ:ℝ)(hσ:0<σ)(x:ℝ)(hx:1<x) :
    (isotropic (ι:=Fin m×Fin n) (⟨σ^2,sq_nonneg σ⟩:ℝ≥0)).real (relativeSingularGap A x) ≤
       33*(m+n+1:ℝ)^7*max 1 σ/(σ*Real.sqrt x) := by
  let v:ℝ≥0:=⟨σ^2,sq_nonneg σ⟩
  let μ:Measure (FlatRect m n):=isotropic v
  let D:ℝ:=m+n+1
  let rho:ℝ:=max 1 σ
  have hR:1≤rho:=le_max_left _ _
  have hRs:σ≤rho:=le_max_right _ _
  have hRpos:0<rho:=by linarith
  let r:=Real.sqrt x
  let eps:=2*D^2*rho/r
  let η:=1/(2*D)
  have hD:0<D:=by dsimp [D];positivity
  have hD1:1≤D:=by dsimp [D];linarith [(Nat.cast_nonneg m : 0≤(m:ℝ)),(Nat.cast_nonneg n : 0≤(n:ℝ))]
  have hr:0<r:=Real.sqrt_pos.2 (by linarith)
  have hr1:1≤r:=by dsimp [r];rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt hx.le
  have hv:v≠0:=by intro hh;have e:=congrArg (fun a:ℝ≥0=>(a:ℝ)) hh;change σ^2=0 at e;nlinarith
  have heps:0≤eps:=by dsimp [eps]; positivity
  have hη:0<η:=by dsimp [η];positivity
  let I:=((Fin m×Fin n)×Bool)
  let S:=fun q:I=>edgeWitness (dFamily A) (L q.1.1) (R q.1.2) q.2 eps η
  let T:Set (FlatRect m n):={g|∃q:Fin m×Fin n,rho*r≤|g q|}
  have hden:(Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹≤σ⁻¹:=gaussian_density_sigma σ hσ
  have h_each (q:I):μ.real (S q)≤(m+n:ℝ)*σ⁻¹*(2*(eps/η^2)):=by
    have h:=edge_witness_probability (dFamily A) (fun g=>dilation_symmetric _) q.1
      (L q.1.1) (R q.1.2) q.2 eps η heps hη v hv
      (measurable_edge_witness _ (continuous_dFamily A) _ _ _ _ _)
      (fun g t=>dFamily_minor_const A g q.1 t) (fun g t u=>dFamily_action A g q.1 t u)
    have hh:=ENNReal.toReal_mono (by finiteness) h
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (show 0≤(Real.sqrt (2*Real.pi*v))⁻¹ by positivity),
      ENNReal.toReal_ofReal (show 0≤2*(eps/η^2) by positivity)] at hh
    have ht : μ.real (S q)≤(m+n:ℝ)*((Real.sqrt (2*Real.pi*v))⁻¹)*(2*(eps/η^2)):=by
      convert hh using 1 <;> push_cast <;> ring
    exact ht.trans (by gcongr)
  have hcount:(Fintype.card I:ℝ)≤2*D^2:=by
    simp [I,Fintype.card_prod,Fintype.card_bool,D]
    nlinarith [mul_nonneg (Nat.cast_nonneg m:0≤(m:ℝ)) (Nat.cast_nonneg n:0≤(n:ℝ)),sq_nonneg (m:ℝ),sq_nonneg (n:ℝ)]
  have hUnion:μ.real (⋃q:I,S q)≤32*D^7*rho/(σ*r):=by
    calc
      _≤∑q:I,μ.real (S q):=measureReal_iUnion_fintype_le _
      _≤∑_q:I,(m+n:ℝ)*σ⁻¹*(2*(eps/η^2)):=sum_le_sum (fun q _=>h_each q)
      _=(Fintype.card I:ℝ)*((m+n:ℝ)*σ⁻¹*(2*(eps/η^2))):=by simp [nsmul_eq_mul]
      _≤(2*D^2)*(D*σ⁻¹*(2*(eps/η^2))):=by gcongr;dsimp [D];linarith
      _=_:=by dsimp [eps,η];field_simp;ring
  have hTail:μ.real T≤D^7*rho/(σ*r):=by
    have h:=rectangle_tail (m:=m) (n:=n) v (rho*r) (by positivity)
    have hmn:(m:ℝ)*n≤D^2:=by dsimp [D];nlinarith [mul_nonneg (Nat.cast_nonneg m:0≤(m:ℝ)) (Nat.cast_nonneg n:0≤(n:ℝ))]
    have hσR : (v:ℝ)≤rho^2 := by change σ^2≤rho^2; exact pow_le_pow_left₀ hσ.le hRs 2
    calc
      _≤(m:ℝ)*n*(v:ℝ)/(rho*r)^2:=h
      _≤D^2*rho^2/(rho*r)^2:=by gcongr
      _=D^2/r^2:=by field_simp <;> ring
      _≤D^7/r^2:=div_le_div_of_nonneg_right (pow_le_pow_right₀ hD1 (by norm_num)) (by positivity)
      _≤D^7*rho/(σ*r):=by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hh : σ*r≤rho*r^2 := by nlinarith [mul_le_mul_of_nonneg_right hRs hr.le,mul_nonneg hRpos.le (mul_nonneg hr.le (sub_nonneg.mpr hr1))]
        nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤D^7 by positivity)]
  change μ.real (relativeSingularGap A x)≤33*D^7*rho/(σ*r)
  calc
    _≤μ.real ((⋃q:I,S q)∪T):=measureReal_mono (relative_gap_cover_all m n hEmb A hF rho hR x hx)
    _≤μ.real (⋃q:I,S q)+μ.real T:=measureReal_union_le _ _
    _≤32*D^7*rho/(σ*r)+D^7*rho/(σ*r):=add_le_add hUnion hTail
    _=_:=by ring

#print axioms all_noise_from_embedding
end C24Recovered
