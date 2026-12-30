import SpielmanISMPDegenerateRound
namespace ISMPDegenerateRound
open Set Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {I E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Arbitrary approximate feasibility errors can be repaired uniformly,
without a bound on the approximate point norm. -/
theorem approximate_feasible_correction (A:E→L[ℝ]Y I)(b:Y I)
    (goal:ℝ)(hg:0<goal):
    ∃r:ℝ,0<r∧∀x:E,(∀i,-r≤slack A b x i)→
      ∃z:E,feasible A b z ∧ ‖z-x‖<goal:=by
  classical
  obtain ⟨η,C,hη,hC,hcorr⟩:=uniform_correction A b
  let K:ℝ:=‖A‖*C+2
  have hK:1<K:=by unfold K;nlinarith [norm_nonneg A,hC.le]
  have hKp:0<K:=by linarith
  let B:ℝ:=min (η/2) (goal/(2*C))
  have hB:0<B:=lt_min (by positivity) (by positivity)
  let r:ℝ:=B/K^(Fintype.card I+1)
  have hr:0<r:=by unfold r;positivity
  refine ⟨r,hr,?_⟩
  intro x hx
  obtain ⟨j,hj⟩:=separated_threshold (slack A b x) r K hr hK
  let t:ℝ:=r*K^j.val
  have ht:0<t:=by unfold t;positivity
  have hrt:r≤t:=by
    have hp:=pow_le_pow_right₀ hK.le (Nat.zero_le j.val)
    simp only [pow_zero] at hp
    dsimp [t]
    calc r=r*1:=by ring
      _≤r*K^j.val:=mul_le_mul_of_nonneg_left hp hr.le
  have htB:t≤B:=by
    have hp:=pow_le_pow_right₀ hK.le (show j.val≤Fintype.card I+1 from j.isLt.le)
    have hmul:=mul_le_mul_of_nonneg_left hp hr.le
    have hEq:r*K^(Fintype.card I+1)=B:=by
      dsimp [r];field_simp
    rw [hEq] at hmul
    exact hmul
  have htη:t<η:=(htB.trans (min_le_left _ _)).trans_lt (by linarith)
  have hCtg:C*t<goal:=by
    have hh:=mul_le_mul_of_nonneg_left (htB.trans (min_le_right _ _)) hC.le
    have he:C*(goal/(2*C))=goal/2:=by field_simp
    rw [he] at hh
    linarith
  let T:Finset I:=Finset.univ.filter (fun i:I=>slack A b x i≤t)
  have hmask:‖mask T (slack A b x)‖≤t:=by
    apply (pi_norm_le_iff_of_nonneg ht.le).2
    intro i
    by_cases hi:i∈T
    · have hhi : slack A b x i≤t:=(Finset.mem_filter.mp hi).2
      have hlow : -t≤slack A b x i:= (neg_le_neg hrt).trans (hx i)
      have habs := abs_le.mpr ⟨hlow,hhi⟩
      simpa [mask,hi,Real.norm_eq_abs] using habs
    · simp [mask,hi,ht.le]
  obtain ⟨z,hz,hzn⟩:=hcorr T x (hmask.trans_lt htη)
  have hdist:‖z-x‖≤C*t:=hzn.trans (mul_le_mul_of_nonneg_left hmask hC.le)
  refine ⟨z,?_,hdist.trans_lt hCtg⟩
  intro i
  by_cases hi:i∈T
  · rw [(mem_equations_iff A b T z).mp hz i hi]
  · have hlt:t<slack A b x i:=by
      by_contra! h
      exact hi (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
    have hbig:K*t<slack A b x i:=by
      have hh:=hj i
      have he:r*K^(j.val+1)=K*t:=by simp [t,pow_succ];ring
      rw [he] at hh
      exact lt_of_not_ge (fun h=>hh ⟨hlt,h⟩)
    have hAdist:‖A (z-x)‖≤‖A‖*(C*t):=
      (A.le_opNorm (z-x)).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
    have hai:|(A (z-x)) i|≤‖A‖*(C*t):=by
      have hh : |(A (z-x)) i|≤‖A (z-x)‖ := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (A (z-x)) i)
      exact hh.trans hAdist
    have hav:(A (z-x)) i≤‖A‖*(C*t):=(le_abs_self _).trans hai
    simp only [map_sub,Pi.sub_apply] at hav
    unfold slack at hbig ⊢
    simp only [Pi.sub_apply] at hbig ⊢
    dsimp [K] at hbig
    nlinarith

def active (A:E→L[ℝ]Y I)(b:Y I)(x:E):Finset I :=
  Finset.univ.filter (fun i=>slack A b x i=0)

def activeMap (A:E→L[ℝ]Y I)(b:Y I)(x:E):E→L[ℝ]Y I:=
  (maskedMap A (active A b x)).toContinuousLinearMap

lemma activeMap_coord (A:E→L[ℝ]Y I)(b:Y I)(x d:E)(i:I):
    activeMap A b x d i=if i∈active A b x then A d i else 0:=rfl

/-- An attained optimum admits no strictly improving feasible tangent. -/
theorem no_improving_tangent (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x:E)
    (hx:feasible A b x)(hopt:∀z:E,feasible A b z→c z≤c x)
    (d:E)(hd:feasible (activeMap A b x) 0 d):c d≤0:=by
  classical
  by_contra! hc
  obtain ⟨τ,hτ,hτ'⟩:=finite_positive_lower
    (fun i:I=>if i∈active A b x then 1 else slack A b x i/(|A d i|+1)) (fun i=>by
      by_cases hi:i∈active A b x
      · simp [hi]
      · have hne:slack A b x i≠0:=fun h=>hi (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
        have hs:0<slack A b x i:=lt_of_le_of_ne (hx i) hne.symm
        change 0 < (if i∈active A b x then 1 else slack A b x i/(|A d i|+1))
        rw [if_neg hi]
        exact div_pos hs (by positivity))
  have hfeas:feasible A b (x+τ•d):=by
    intro i
    have hs:slack A b (x+τ•d) i=slack A b x i-τ*A d i:=by
      simp [slack,map_add,map_smul];ring
    rw [hs]
    by_cases hi:i∈active A b x
    · have hh : slack A b x i=0:=(Finset.mem_filter.mp hi).2
      have hdi:=hd i
      simp [slack,activeMap_coord,hi] at hdi
      rw [hh]
      nlinarith
    · have hh:=hτ' i
      simp [hi] at hh
      have he := (le_div_iff₀ (by positivity : 0 < |A d i|+1)).mp hh
      have hmul:=mul_le_mul_of_nonneg_left (le_abs_self (A d i)) hτ.le
      nlinarith
  have hh:=hopt _ hfeas
  simp only [map_add,map_smul,smul_eq_mul] at hh
  nlinarith

/-- Strict right-hand side relaxation of tangent constraints is still
incompatible with a unit objective improvement, for some positive radius. -/
theorem infeasible_relaxed_tangent (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)(x:E)
    (hx:feasible A b x)(hopt:∀z:E,feasible A b z→c z≤c x):
    ∃r:ℝ,0<r∧∀d:E,(∀i,activeMap A b x d i≤r)→c d<1:=by
  let e:ℝ:=1/(2*(‖c‖+1))
  have he:0<e:=by unfold e;positivity
  obtain ⟨r,hr,h⟩:=approximate_feasible_correction (activeMap A b x) 0 e he
  refine ⟨r,hr,?_⟩
  intro d hd
  obtain ⟨z,hz,hdist⟩:=h d (fun i=>by simpa [slack] using neg_le_neg (hd i))
  have htz:=no_improving_tangent A b c x hx hopt z hz
  have hnorm:‖c (d-z)‖≤‖c‖*‖d-z‖:=c.le_opNorm _
  rw [norm_sub_rev] at hnorm
  have hle:‖c‖*‖z-d‖≤‖c‖*e:=mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
  have hsmall:‖c‖*e<1:=by
    unfold e
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [norm_nonneg c]
  have hh : c (d-z)<1:=(le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using (hnorm.trans hle).trans_lt hsmall)
  rw [map_sub] at hh
  linarith

#print axioms approximate_feasible_correction
#print axioms no_improving_tangent
#print axioms infeasible_relaxed_tangent
end
end ISMPDegenerateRound
