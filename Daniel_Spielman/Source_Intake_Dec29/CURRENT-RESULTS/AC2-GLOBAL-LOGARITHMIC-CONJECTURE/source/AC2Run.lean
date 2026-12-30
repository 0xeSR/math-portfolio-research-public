import AC2Event
open Classical
namespace AC2
noncomputable section

/-- Finite execution of a history-dependent algorithm; state may include
the entire observed history and the dynamically chosen graph ordering. -/
def run {S:Type*}(step:S→Law S):ℕ→S→Law S
  | 0, s =>pureL s
  | k+1, s =>bindL (step s) (run step k)

lemma run_support {S:Type*}(step:S→Law S)(P:S→Prop)
    (h:∀s,P s→∀z∈step s,P z.1)(k:ℕ)(s:S)(hs:P s):
    ∀z∈run step k s,P z.1:=by
  induction k generalizing s with
  |zero=>intro z hz;simp [run,pureL] at hz;subst z;exact hs
  |succ k ih=>
    intro z hz
    simp only [run,bindL] at hz
    obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp hz
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
    exact ih a.1 (h s hs a ha) b hb

lemma run_good {S:Type*}(step:S→Law S)(P:S→Prop)
    (hg:∀s,P s→good (step s))(hp:∀s,P s→∀z∈step s,P z.1)(k:ℕ)(s:S)(hs:P s):
    good (run step k s):=by
  induction k generalizing s with
  |zero=>exact good_pure _
  |succ k ih=>exact good_bind _ (hg s hs) _ (fun a ha=>ih a.1 (hp s hs a ha))

lemma expect_eq_on {A:Type*}(D:Law A)(hD:good D)(f g:A→ℝ)(h:∀z∈D,f z.1=g z.1):
    expect D f=expect D g:=le_antisymm (expect_mono D hD.1 f g (fun z hz=>le_of_eq (h z hz)))
      (expect_mono D hD.1 g f (fun z hz=>le_of_eq (h z hz).symm))

/-- Tower identity for finite admissible adaptive execution; the per-state
moment identity must hold for the actual next-state sampling rule. -/
theorem run_expect {S:Type*}(step:S→Law S)(P:S→Prop)(f:S→ℝ)
    (hg:∀s,P s→good (step s))(hp:∀s,P s→∀z∈step s,P z.1)
    (hm:∀s,P s→expect (step s) f=f s)(k:ℕ)(s:S)(hs:P s):
    expect (run step k s) f=f s:=by
  induction k generalizing s with
  |zero=>exact expect_pure _ _
  |succ k ih=>
    rw [run,expect_bind]
    calc
      _ = expect (step s) f:=expect_eq_on _ (hg s hs) _ _ (fun a ha=>ih a.1 (hp s hs a ha))
      _ = _:=hm s hs

lemma prob_support_all {A:Type*}(D:Law A)(hg:good D)(P:A→Prop)(h:∀z∈D,P z.1):
    prob D P=1:=by
  unfold prob
  calc
    _=expect D (fun _=>1):=by
      apply expect_eq_on D hg
      intro z hz;simp [h z hz]
    _=1:=hg.2

lemma prob_support_none {A:Type*}(D:Law A)(hg:good D)(P:A→Prop)(h:∀z∈D,¬P z.1):
    prob D P=0:=by
  unfold prob
  calc
    _=expect D (fun _=>0):=by
      apply expect_eq_on D hg
      intro z hz;simp [h z hz]
    _=0:=by rw [expect_const,mul_zero]

/-- Repeated conditional trials need not be statistically independent.
Uniform conditional success q and persistence suffice. -/
theorem run_failure_le {S:Type*}(step:S→Law S)(P C:S→Prop)(q:ℝ)(hq:0≤q)(hQ:q≤1)
    (hg:∀s,P s→good (step s))(hp:∀s,P s→∀z∈step s,P z.1)
    (hkeep:∀s,P s→C s→∀z∈step s,C z.1)
    (htrial:∀s,P s→¬C s→q≤prob (step s) C)(k:ℕ)(s:S)(hs:P s):
    prob (run step k s) (fun t=>¬C t)≤(1-q)^k:=by
  induction k generalizing s with
  |zero=>rw [run,prob_pure,pow_zero];split_ifs <;> norm_num
  |succ k ih=>
    have hmass:=hg s hs
    have hstay:∀a∈step s,C a.1→prob (run step k a.1) (fun t=>¬C t)=0:=by
      intro a ha hCa
      apply prob_support_none _ (run_good step P hg hp k a.1 (hp s hs a ha))
      intro z hz
      have hInv:∀s',P s'∧C s'→∀b∈step s',P b.1∧C b.1:=
        fun s' h b hb=>⟨hp s' h.1 b hb,hkeep s' h.1 h.2 b hb⟩
      exact not_not_intro (run_support step (fun t=>P t∧C t) hInv k a.1 ⟨hp s hs a ha,hCa⟩ z hz).2
    rw [run,prob_bind]
    have hB:=expect_mono (step s) hmass.1
      (fun t=>prob (run step k t) (fun u=>¬C u))
      (fun t=>if C t then 0 else (1-q)^k) (by
        intro a ha
        change prob (run step k a.1) (fun u=>¬C u)≤(if C a.1 then 0 else (1-q)^k)
        by_cases hCa:C a.1
        · rw [if_pos hCa,hstay a ha hCa]
        · rw [if_neg hCa];exact ih a.1 (hp s hs a ha))
    refine hB.trans ?_
    have he:(fun t:S=>if C t then (0:ℝ) else (1-q)^k)=
        fun t=>(1-q)^k*(@ite ℝ (¬C t) (Classical.propDecidable _) 1 0):=by funext t;by_cases h:C t <;> simp [h]
    rw [he,expect_scale]
    change (1-q)^k*prob (step s) (fun t=>¬C t)≤(1-q)^(k+1)
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    by_cases hCs:C s
    · rw [prob_support_none _ hmass _ (fun a ha=>not_not_intro (hkeep s hs hCs a ha))]
      linarith
    · have hcomp:=prob_compl (step s) hmass C
      linarith [htrial s hs hCs]


theorem run_failure_progress {S:Type*}(step:S→Law S)(P C:S→Prop)(progress:S→ℕ)(q:ℝ)(hq:0≤q)(hQ:q≤1)
    (hg:∀s,P s→good (step s))(hp:∀s,P s→∀z∈step s,P z.1)
    (hkeep:∀s,P s→C s→∀z∈step s,C z.1)
    (htrial:∀s,P s→0<progress s→¬C s→q≤prob (step s) C)
    (hprog:∀s,P s→0<progress s→∀z∈step s,progress s≤progress z.1+1)
    (k:ℕ)(s:S)(hs:P s)(hk:k≤progress s):
    prob (run step k s) (fun t=>¬C t)≤(1-q)^k:=by
  induction k generalizing s with
  |zero=>rw [run,prob_pure,pow_zero];split_ifs <;> norm_num
  |succ k ih=>
    have hpositive:0<progress s:=by omega
    have hmass:=hg s hs
    have hstay:∀a∈step s,C a.1→prob (run step k a.1) (fun t=>¬C t)=0:=by
      intro a ha hCa
      apply prob_support_none _ (run_good step P hg hp k a.1 (hp s hs a ha))
      intro z hz
      have hInv:∀s',P s'∧C s'→∀b∈step s',P b.1∧C b.1:=
        fun s' h b hb=>⟨hp s' h.1 b hb,hkeep s' h.1 h.2 b hb⟩
      exact not_not_intro (run_support step (fun t=>P t∧C t) hInv k a.1 ⟨hp s hs a ha,hCa⟩ z hz).2
    rw [run,prob_bind]
    have hB:=expect_mono (step s) hmass.1
      (fun t=>prob (run step k t) (fun u=>¬C u))
      (fun t=>if C t then 0 else (1-q)^k) (by
        intro a ha
        change prob (run step k a.1) (fun u=>¬C u)≤(if C a.1 then 0 else (1-q)^k)
        by_cases hCa:C a.1
        · rw [if_pos hCa,hstay a ha hCa]
        · rw [if_neg hCa];exact ih a.1 (hp s hs a ha) (by have := hprog s hs hpositive a ha;omega))
    refine hB.trans ?_
    have he:(fun t:S=>if C t then (0:ℝ) else (1-q)^k)=
        fun t=>(1-q)^k*(@ite ℝ (¬C t) (Classical.propDecidable _) 1 0):=by funext t;by_cases h:C t <;> simp [h]
    rw [he,expect_scale]
    change (1-q)^k*prob (step s) (fun t=>¬C t)≤(1-q)^(k+1)
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    by_cases hCs:C s
    · rw [prob_support_none _ hmass _ (fun a ha=>not_not_intro (hkeep s hs hCs a ha))]
      linarith
    · have hcomp:=prob_compl (step s) hmass C
      linarith [htrial s hs hpositive hCs]

lemma run_success_ge {S:Type*}(step:S→Law S)(P C:S→Prop)(q:ℝ)(hq:0≤q)(hQ:q≤1)
    (hg:∀s,P s→good (step s))(hp:∀s,P s→∀z∈step s,P z.1)
    (hkeep:∀s,P s→C s→∀z∈step s,C z.1)
    (htrial:∀s,P s→¬C s→q≤prob (step s) C)(k:ℕ)(s:S)(hs:P s):
    1-(1-q)^k≤prob (run step k s) C:=by
  have hh:=run_failure_le step P C q hq hQ hg hp hkeep htrial k s hs
  have hc:=prob_compl _ (run_good step P hg hp k s hs) C
  linarith

/-- A simple rational bound avoids needing a transcendental estimate:
(1−q)^R≤1/(1+Rq), so Rq≥1 implies success at least one half. -/
lemma fail_power_le (q:ℝ)(hq:0≤q)(hQ:q≤1)(k:ℕ):
    (1-q)^k≤1/(1+(k:ℝ)*q):=by
  have h1:0≤1-q:=by linarith
  have hs:0≤1+q:=by linarith
  have hp:(1-q)^k*(1+q)^k≤1:=by
    rw [←mul_pow]
    apply (pow_le_one₀ (mul_nonneg h1 hs) (by nlinarith [sq_nonneg q]))
  have hb:1+(k:ℝ)*q≤(1+q)^k:=by
    clear hp
    induction k with
    |zero=>simp
    |succ k ih=>
      rw [pow_succ]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ih hs,mul_nonneg (show 0≤(k:ℝ) by positivity) (sq_nonneg q)]
  apply (le_div_iff₀ (by positivity :0<1+(k:ℝ)*q)).2
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg h1 k)).trans hp

lemma replicated_failure_half (q:ℝ)(hq:0≤q)(hQ:q≤1)(k:ℕ)(hk:1≤(k:ℝ)*q):
    (1-q)^k≤1/2:=by
  refine (fail_power_le q hq hQ k).trans ?_
  apply one_div_le_one_div_of_le (by norm_num)
  linarith

#print axioms run_expect
#print axioms run_success_ge
#print axioms replicated_failure_half
end
end AC2
