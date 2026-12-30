import SpielmanISMPDegenerateRoundGeom
namespace ISMPDegenerateRound
open Set Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {I E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma finite_positive_lower {J:Type*}[Fintype J](f:J→ℝ)(hf:∀j,0<f j):
    ∃η:ℝ,0<η∧∀j,η≤f j:=by
  classical
  have aux (s:Finset J):∃η:ℝ,0<η∧∀j∈s,η≤f j:=by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨η,hη,h⟩:=ih
      refine ⟨min η (f j),lt_min hη (hf j),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h _ hk)
  obtain ⟨η,hη,h⟩:=aux Finset.univ
  exact ⟨η,hη,fun j=>h j (mem_univ _)⟩

lemma finite_positive_upper {J:Type*}[Fintype J](f:J→ℝ)(hf:∀j,0<f j):
    ∃C:ℝ,0<C∧∀j,f j≤C:=by
  classical
  have aux (s:Finset J):∃C:ℝ,0<C∧∀j∈s,f j≤C:=by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨C,hC,h⟩:=ih
      refine ⟨max C (f j),hC.trans_le (le_max_left _ _),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact le_max_right _ _
      · exact (h _ hk).trans (le_max_left _ _)
  obtain ⟨C,hC,h⟩:=aux Finset.univ
  exact ⟨C,hC,fun j=>h j (mem_univ _)⟩

theorem uniform_correction (A : E →L[ℝ] Y I) (b : Y I):
    ∃η C:ℝ,0<η∧0<C∧∀T:Finset I,∀x:E,‖mask T (slack A b x)‖<η→
      ∃z∈equations A b T,‖z-x‖≤C*‖mask T (slack A b x)‖:=by
  choose η C hη hC h using fun T:Finset I=>single_equation_correction A b T
  obtain ⟨e,he,hE⟩:=finite_positive_lower η hη
  obtain ⟨K,hK,hK'⟩:=finite_positive_upper C hC
  refine ⟨e,K,he,hK,?_⟩
  intro T x hx
  obtain ⟨z,hz,hn⟩:=h T x (hx.trans_le (hE T))
  exact ⟨z,hz,hn.trans (mul_le_mul_of_nonneg_right (hK' T) (norm_nonneg _))⟩

theorem separated_threshold (s:I→ℝ)(r K:ℝ)(hr:0<r)(hK:1<K):
    ∃j:Fin (Fintype.card I+1),∀i:I,
      ¬(r*K^j.val<s i∧s i≤r*K^(j.val+1)):=by
  by_contra! h
  choose f hf using h
  have hInj:Function.Injective f:=by
    intro j k he
    by_contra hjk
    rcases lt_or_gt_of_ne hjk with hlt|hlt
    · have hh : j.val+1≤k.val:=Nat.succ_le_of_lt hlt
      have hpow:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK.le hh) hr.le
      have h1:s (f j)≤r*K^k.val:=(hf j).2.trans hpow
      rw [he] at h1
      exact (not_lt_of_ge h1) (hf k).1
    · have hh : k.val+1≤j.val:=Nat.succ_le_of_lt hlt
      have hpow:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK.le hh) hr.le
      have h1: s (f k)≤r*K^j.val:=(hf k).2.trans hpow
      rw [← he] at h1
      exact (not_lt_of_ge h1) (hf j).1
  have hcard:=Fintype.card_le_of_injective f hInj
  rw [Fintype.card_fin] at hcard
  omega

def feasible (A:E→L[ℝ]Y I)(b:Y I)(x:E):Prop:=∀i,0≤slack A b x i
def defect (A:E→L[ℝ]Y I)(b dualW:Y I)(x:E):ℝ:=∑i,dualW i*slack A b x i

def isProjection (A:E→L[ℝ]Y I)(b:Y I)(T:Finset I)(x z:E):Prop:=
  z∈equations A b T ∧ ∀w∈equations A b T,‖z-x‖≤‖w-x‖

def prefixes (s:I→ℝ):Finset (Finset I):=
  insert ∅ (Finset.univ.image (fun i:I=>Finset.univ.filter (fun j:I=>s j≤s i)))

lemma prefixes_card (s:I→ℝ): (prefixes s).card≤Fintype.card I+1:=by
  classical
  unfold prefixes
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)

lemma threshold_prefix (s:I→ℝ)(t:ℝ):
    Finset.univ.filter (fun i:I=>s i≤t)∈prefixes s:=by
  classical
  let T:Finset I:=Finset.univ.filter (fun i:I=>s i≤t)
  change T∈prefixes s
  by_cases h:T.Nonempty
  · obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image T s h
    have hi' : s i≤t:=(Finset.mem_filter.mp hi).2
    have he:T=Finset.univ.filter (fun j:I=>s j≤s i):=by
      ext j
      constructor
      · intro hj
        exact Finset.mem_filter.mpr ⟨mem_univ _,hmax j hj⟩
      · intro hj
        exact Finset.mem_filter.mpr ⟨mem_univ _,((Finset.mem_filter.mp hj).2).trans hi'⟩
    unfold prefixes
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i,mem_univ _,he.symm⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [prefixes]

/-- Nondegenerate or degenerate, bounded or unbounded optimal face: if a
dual optimum exists, a finite positive gap threshold suffices for polynomially
many slack-prefix affine projections to recover an exact primal optimum. -/
theorem exact_degenerate_termination (A:E→L[ℝ]Y I)(b dualW:Y I)(hdualW:∀i,0≤dualW i):
    ∃δ:ℝ,0<δ∧∀x:E,feasible A b x→defect A b dualW x<δ→
      ∃T∈prefixes (slack A b x),
      (∃z,isProjection A b T x z) ∧
      ∀z,isProjection A b T x z→feasible A b z∧defect A b dualW z=0:=by
  classical
  obtain ⟨η,C,hη,hC,hcorr⟩:=uniform_correction A b
  obtain ⟨γ,hγ,hγ'⟩:=finite_positive_lower (fun i:I=>if 0<dualW i then dualW i else 1)
    (fun i=>by change 0<(if 0<dualW i then dualW i else 1); split <;> positivity)
  let K:ℝ:=‖A‖*C+2
  have hK:1<K:=by unfold K; nlinarith [norm_nonneg A,hC.le]
  have hKp:0<K:=by linarith
  let r:ℝ:=η/(2*K^(Fintype.card I+1))
  have hr:0<r:=by unfold r; positivity
  refine ⟨γ*r,by positivity,?_⟩
  intro x hx hgap
  obtain ⟨j,hj⟩:=separated_threshold (slack A b x) r K hr hK
  let t:ℝ:=r*K^j.val
  have ht:0<t:=by unfold t; positivity
  have hrt:r≤t:=by
    have hp:=pow_le_pow_right₀ hK.le (Nat.zero_le j.val)
    simp only [pow_zero] at hp
    dsimp [t]
    calc r=r*1:=by ring
      _≤r*K^j.val:=mul_le_mul_of_nonneg_left hp hr.le
  have htη:t<η:=by
    have hp:=pow_le_pow_right₀ hK.le (show j.val≤Fintype.card I+1 from j.isLt.le)
    have hmul:=mul_le_mul_of_nonneg_left hp hr.le
    have hEq:r*K^(Fintype.card I+1)=η/2:=by
      dsimp [r]
      field_simp
    rw [hEq] at hmul
    exact (show t≤η/2 from hmul).trans_lt (by linarith)
  let T:Finset I:=Finset.univ.filter (fun i:I=>slack A b x i≤t)
  have hTmem:T∈prefixes (slack A b x):=threshold_prefix _ _
  have hTslack (i:I)(hi:i∈T):slack A b x i≤t:=(Finset.mem_filter.mp hi).2
  have hmask:‖mask T (slack A b x)‖≤t:=mask_slack_norm_le A b x T t ht.le hx hTslack
  have hposIn (i:I)(hi:0<dualW i):i∈T:=by
    have hγi:=hγ' i
    rw [if_pos hi] at hγi
    have hle:dualW i*slack A b x i≤defect A b dualW x:=by
      unfold defect
      exact Finset.single_le_sum (fun k _=>mul_nonneg (hdualW k) (hx k)) (mem_univ i)
    have hsmall:slack A b x i<r:=by
      by_contra! h
      have hh:=mul_le_mul hγi h hr.le hi.le
      exact (not_lt_of_ge (hh.trans hle)) hgap
    exact Finset.mem_filter.mpr ⟨mem_univ _,hsmall.le.trans hrt⟩
  obtain ⟨w,hw,hwn⟩:=hcorr T x (hmask.trans_lt htη)
  letI : Nonempty (equations A b T):=⟨⟨w,hw⟩⟩
  let z0:E:=EuclideanGeometry.orthogonalProjection (equations A b T) x
  have hz0:isProjection A b T x z0:=by
    refine ⟨EuclideanGeometry.orthogonalProjection_mem x,?_⟩
    intro z hz
    have hh:dist x z0≤dist x z:=by
      change dist x (EuclideanGeometry.orthogonalProjection (equations A b T) x:E)≤_
      rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
      exact Metric.infDist_le_dist_of_mem hz
    simpa [dist_comm,dist_eq_norm,norm_sub_rev] using hh
  refine ⟨T,hTmem,⟨z0,hz0⟩,?_⟩
  intro z hz
  have hdist:‖z-x‖≤C*t:=
    (hz.2 w hw).trans (hwn.trans (mul_le_mul_of_nonneg_left hmask hC.le))
  have hAdist:‖A (z-x)‖≤‖A‖*(C*t):=
    (A.le_opNorm (z-x)).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  have hfeas:feasible A b z:=by
    intro i
    by_cases hi:i∈T
    · rw [(mem_equations_iff A b T z).mp hz.1 i hi]
    · have hlt:t<slack A b x i:=by
        by_contra! h
        exact hi (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
      have hbig:K*t<slack A b x i:=by
        have hh:=hj i
        have he:r*K^(j.val+1)=K*t:=by simp [t,pow_succ]; ring
        rw [he] at hh
        have hhh:¬slack A b x i≤K*t:=fun h=>hh ⟨hlt,h⟩
        exact lt_of_not_ge hhh
      have hai:|(A (z-x)) i|≤‖A‖*(C*t):=by
        have hh : |(A (z-x)) i|≤‖A (z-x)‖ := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm (A (z-x)) i)
        exact hh.trans hAdist
      have hav:(A (z-x)) i≤‖A‖*(C*t):=(le_abs_self _).trans hai
      simp only [map_sub,Pi.sub_apply] at hav
      unfold slack at hbig ⊢
      simp only [Pi.sub_apply] at hbig ⊢
      dsimp [K] at hbig
      nlinarith
  refine ⟨hfeas,?_⟩
  unfold defect
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi:0<dualW i
  · rw [(mem_equations_iff A b T z).mp hz.1 i (hposIn i hi),mul_zero]
  · have he:dualW i=0:=le_antisymm (le_of_not_gt hi) (hdualW i)
    simp [he]

#print axioms prefixes_card
#print axioms threshold_prefix
#print axioms separated_threshold
#print axioms exact_degenerate_termination
end
end ISMPDegenerateRound
