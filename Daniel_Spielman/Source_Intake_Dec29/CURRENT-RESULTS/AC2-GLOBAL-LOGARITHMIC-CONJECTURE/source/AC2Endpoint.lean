import AC2Run
import AC2Global
import ACRayleigh
import ACAmplification
open Classical
namespace AC2
noncomputable section

/-- Each permitted selector law chooses a pivot and an actual permutation
of its grouped neighbors; the law may depend on the complete past state.
The precise degree and increasing-weight restrictions are supplied by
the graph-phase argument. The expectation proof works for every permutation. -/
abbrev Selector (V:Type*) := ElimState V → Law (V × List (Neighbor V))

def admissibleSelector {V:Type*}(select:Selector V):Prop :=
  ∀s,validState s→good (select s) ∧
    ∀z∈select s,(group z.1.1 s.edges).Perm z.1.2

def adaptiveSourceStep {V:Type*}(select:Selector V)(s:ElimState V):Law (ElimState V) :=
  bindL (select s) (fun a=>sourceStep s a.1 a.2)

lemma adaptive_good {V:Type*}(select:Selector V)(ha:admissibleSelector select)
    (s:ElimState V)(hs:validState s):good (adaptiveSourceStep select s):=by
  exact good_bind _ (ha s hs).1 _
    (fun z hz=>sourceStep_good s z.1.1 z.1.2 hs ((ha s hs).2 z hz))

lemma adaptive_valid {V:Type*}(select:Selector V)(ha:admissibleSelector select)
    (s:ElimState V)(hs:validState s):∀z∈adaptiveSourceStep select s,validState z.1:=by
  intro z hz
  simp only [adaptiveSourceStep,bindL] at hz
  obtain ⟨a,ha',hm⟩:=List.mem_flatMap.mp hz
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
  exact sourceStep_valid s a.1.1 a.1.2 hs ((ha s hs).2 a ha') b hb

theorem adaptive_moment {V:Type*}(select:Selector V)(ha:admissibleSelector select)
    (s:ElimState V)(hs:validState s)(x:V→ℝ):
    expect (adaptiveSourceStep select s) (fun t=>totalEnergy t x)=totalEnergy s x:=by
  rw [adaptiveSourceStep,expect_bind]
  calc
    _=expect (select s) (fun _=>totalEnergy s x):=by
      apply expect_eq_on _ (ha s hs).1
      intro z hz
      exact sourceStep_moment s z.1.1 z.1.2 hs ((ha s hs).2 z hz) x
    _=_:=by rw [expect_const,(ha s hs).1.2,one_mul]

/-- This is the conditional martingale identity on every realized prefix
state: the test vector can depend on the entire prefix but is held fixed
during the continuation. -/
theorem actual_continuation_expect {V:Type*}(select:Selector V)(ha:admissibleSelector select)
    (k:ℕ)(s:ElimState V)(hs:validState s)(x:V→ℝ):
    expect (run (adaptiveSourceStep select) k s) (fun t=>totalEnergy t x)=totalEnergy s x:=
  run_expect _ validState _ (adaptive_good select ha) (adaptive_valid select ha)
    (fun s hs=>adaptive_moment select ha s hs x) k s hs

/-- On a bad center-prefix state, the actual adaptive continuation keeps
the full factor energy below twice the prefix bound with probability ≥1/2. -/
theorem actual_continuation_half {V:Type*}(select:Selector V)(ha:admissibleSelector select)
    (k:ℕ)(s:ElimState V)(hs:validState s)(x:V→ℝ)(r:ℝ)(hr:0<r)
    (hsmall:totalEnergy s x≤3/r):
    1/2≤prob (run (adaptiveSourceStep select) k s) (fun t=>factorEnergy t x≤6/r):=by
  let D:=run (adaptiveSourceStep select) k s
  have hg:good D:=run_good _ validState (adaptive_good select ha) (adaptive_valid select ha) k s hs
  have hv:∀z∈D,validState z.1:=
    run_support _ validState (adaptive_valid select ha) k s hs
  have hE:expect D (fun t=>totalEnergy t x)=totalEnergy s x:=
    actual_continuation_expect select ha k s hs x
  have ht:0<(6:ℝ)/r:=by positivity
  have hM:=prob_markov D hg (fun t=>totalEnergy t x) (fun z hz=>total_nonneg z.1 (hv z hz) x) (6/r) ht
  rw [hE] at hM
  have hh : totalEnergy s x/(6/r)≤1/2:=by
    apply (div_le_iff₀ ht).2
    convert hsmall using 1 <;> ring
  have hC:=prob_compl D hg (fun t=>totalEnergy t x≤6/r)
  have hC':prob D (fun t=>¬totalEnergy t x≤6/r)=prob D (fun t=>6/r<totalEnergy t x):=
    prob_pred_congr _ _ _ (fun _=>not_le)
  rw [hC'] at hC
  have hhalf:1/2≤prob D (fun t=>totalEnergy t x≤6/r):=by linarith [hM.trans hh,hC]
  exact hhalf.trans (prob_mono D hg _ _ (by
    intro z hz h
    exact (factor_le_total z.1 (hv z hz) x).trans h))

lemma adaptive_factor_mono {V:Type*}(select:Selector V)(ha:admissibleSelector select)
    (s:ElimState V)(hs:validState s)(x:V→ℝ):
    ∀z∈adaptiveSourceStep select s,factorEnergy s x≤factorEnergy z.1 x:=by
  intro z hz
  simp only [adaptiveSourceStep,bindL] at hz
  obtain ⟨a,ha',hm⟩:=List.mem_flatMap.mp hz
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
  exact sourceStep_factor_mono s a.1.1 a.1.2 hs ((ha s hs).2 a ha') x b hb

theorem actual_continuation_factor_mono {V:Type*}
    (select:Selector V)(ha:admissibleSelector select)(k:ℕ)
    (s:ElimState V)(hs:validState s)(x:V→ℝ):
    ∀z∈run (adaptiveSourceStep select) k s,factorEnergy s x≤factorEnergy z.1 x:=by
  let P (t:ElimState V):Prop:=validState t∧factorEnergy s x≤factorEnergy t x
  have hinv:∀t,P t→∀z∈adaptiveSourceStep select t,P z.1:=by
    intro t ht z hz
    exact ⟨adaptive_valid select ha t ht.1 z hz,ht.2.trans (adaptive_factor_mono select ha t ht.1 x z hz)⟩
  intro z hz
  exact (run_support _ P hinv k s ⟨hs,le_rfl⟩ z hz).2

/-- Spectral interface: extremal positive generalized Rayleigh quotients
of M relative to L on the common-kernel quotient. An actual harmonic test
with energy ratio at most 6/r and an actual quotient-one anchor imply
the condition-number lower bound. -/
theorem actual_factor_condition_witness {V:Type*}(L:(V→ℝ)→ℝ)
    (t:ElimState V)(x a:V→ℝ)(lo hi r:ℝ)(hr:0<r)
    (hL:1≤L x)(hsmall:factorEnergy t x≤6/r)
    (ha:0<L a)(heq:L a≤factorEnergy t a)
    (hlo:0<lo)(hb:∀y,0<L y→lo≤factorEnergy t y/L y∧factorEnergy t y/L y≤hi):
    r/6≤hi/lo:=by
  have hLpos:0<L x:=by linarith
  have hq:factorEnergy t x/L x≤6/r:=by
    apply (div_le_iff₀ hLpos).2
    exact hsmall.trans (by
      have h:=mul_le_mul_of_nonneg_left hL (show 0≤(6:ℝ)/r by positivity)
      simpa using h)
  have hAnchor:1≤factorEnergy t a/L a:=(le_div_iff₀ ha).2 (by simpa using heq)
  have hhi:1≤hi:=hAnchor.trans (hb a ha).2
  have h:=ACRayleigh.condition_from_small_quotient lo hi (factorEnergy t x/L x) (6/r)
    hlo hhi (hb x hLpos).1 hq (by positivity)
  convert h using 1 <;> field_simp

/-- Exact source amplification and full-factor endpoint. Prefix execution
is finite and may be adaptive; the center-phase proof supplies persistence,
one-step q, valid states, a selected bad witness, and the first-pivot anchor.
The continuation is the actual source sampler with arbitrary adaptive
grouped-neighbor selectors. The spectral interface only identifies extrema
with the generalized eigenvalue bounds on the common-kernel quotient. -/
theorem actual_global_condition_probability {V:Type*}
    (phaseStep:ElimState V→Law (ElimState V))(P C:ElimState V→Prop)(progress:ElimState V→ℕ)
    (q r:ℝ)(hq:0≤q)(hQ:q≤1)(hr:0<r)(R k:ℕ)(hRq:1≤(R:ℝ)*q)
    (s0:ElimState V)(hs0:P s0)(hR:R≤progress s0)
    (hgood:∀s,P s→good (phaseStep s))(hvalid:∀s,P s→∀z∈phaseStep s,P z.1)
    (hstate:∀s,P s→validState s)
    (hkeep:∀s,P s→C s→∀z∈phaseStep s,C z.1)
    (htrial:∀s,P s→0<progress s→¬C s→q≤prob (phaseStep s) C)
    (hprog:∀s,P s→0<progress s→∀z∈phaseStep s,progress s≤progress z.1+1)
    (select:Selector V)(hselect:admissibleSelector select)
    (L:(V→ℝ)→ℝ)(witness anchor:ElimState V→V→ℝ)
    (lo hi:ElimState V→ℝ)
    (hwitness:∀s,P s→C s→1≤L (witness s)∧totalEnergy s (witness s)≤3/r)
    (hanchor:∀s,P s→C s→0<L (anchor s)∧L (anchor s)≤factorEnergy s (anchor s))
    (hspectral:∀s,P s→∀t∈run (adaptiveSourceStep select) k s,
        0<lo t.1∧∀y,0<L y→lo t.1≤factorEnergy t.1 y/L y∧factorEnergy t.1 y/L y≤hi t.1):
    1-Real.exp (-1)≤prob (run phaseStep R s0) C ∧
    (1-Real.exp (-1))/2≤prob (bindL (run phaseStep R s0) (run (adaptiveSourceStep select) k))
      (fun t=>r/6≤hi t/lo t):=by
  let D:=run phaseStep R s0
  have hg:good D:=run_good phaseStep P hgood hvalid R s0 hs0
  have hp:∀z∈D,P z.1:=run_support phaseStep P hvalid R s0 hs0
  have hfail:=run_failure_progress phaseStep P C progress q hq hQ hgood hvalid hkeep htrial hprog R s0 hs0 hR
  change prob D (fun t=>¬C t)≤(1-q)^R at hfail
  have hcompl:=prob_compl D hg C
  have hs:1-(1-q)^R≤prob D C:=by linarith
  have hmass:1-Real.exp (-1)≤prob D C:=by
    exact (sub_le_sub_left (ACAmplification.no_success_exp_bound q hQ R hRq) 1).trans hs
  refine ⟨hmass,?_⟩
  let F:=run (adaptiveSourceStep select) k
  have hFg:∀z∈D,good (F z.1):=by
    intro z hz
    exact run_good _ validState (adaptive_good select hselect) (adaptive_valid select hselect)
      k z.1 (hstate z.1 (hp z hz))
  have hlocal:∀z∈D,C z.1→1/2≤prob (F z.1) (fun t=>r/6≤hi t/lo t):=by
    intro z hz hC
    have hP:=hp z hz
    obtain ⟨hL,hsmall⟩:=hwitness z.1 hP hC
    have hw:=actual_continuation_half select hselect k z.1 (hstate z.1 hP)
      (witness z.1) r hr hsmall
    refine hw.trans (prob_mono _ (hFg z hz) _ _ ?_)
    intro t ht henergy
    obtain ⟨hA,hAe'⟩:=hanchor z.1 hP hC
    have hAe:=hAe'.trans (actual_continuation_factor_mono select hselect k z.1 (hstate z.1 hP) (anchor z.1) t ht)
    obtain ⟨hl,hb⟩:=hspectral z.1 hP t ht
    exact actual_factor_condition_witness L t.1 (witness z.1) (anchor z.1)
      (lo t.1) (hi t.1) r hr hL henergy hA hAe hl hb
  have hJ:=prob_bind_lower D hg F hFg C (fun t=>r/6≤hi t/lo t) (1/2) hlocal
  exact (show (1-Real.exp (-1))/2≤prob D C*(1/2) by linarith).trans hJ

/-- The graph phase may store additional bookkeeping in X, such as
unprocessed centers and their choices, and project to the actual
elimination state only after that phase. The probability of a bad phase
is supplied by the progress-aware phase theorem; witnesses and anchors
are required only on full phase outcomes. -/
theorem actual_global_from_prefix {V X:Type*}
    (D:Law X)(hD:good D)(C:X→Prop)(hs:1-Real.exp (-1)≤prob D C)
    (project:X→ElimState V)(hstate:∀z∈D,validState (project z.1))
    (r:ℝ)(hr:0<r)(k:ℕ)(select:Selector V)(hselect:admissibleSelector select)
    (L:(V→ℝ)→ℝ)(witness anchor:X→V→ℝ)
    (lo hi:ElimState V→ℝ)
    (hwitness:∀z∈D,C z.1→1≤L (witness z.1)∧
      totalEnergy (project z.1) (witness z.1)≤3/r)
    (hanchor:∀z∈D,C z.1→0<L (anchor z.1)∧
      L (anchor z.1)≤factorEnergy (project z.1) (anchor z.1))
    (hspectral:∀z∈D,∀t∈run (adaptiveSourceStep select) k (project z.1),
        0<lo t.1∧∀y,0<L y→lo t.1≤factorEnergy t.1 y/L y∧factorEnergy t.1 y/L y≤hi t.1):
    (1-Real.exp (-1))/2≤prob (bindL D (fun t=>run (adaptiveSourceStep select) k (project t)))
      (fun t=>r/6≤hi t/lo t):=by
  let F (t:X):Law (ElimState V):=run (adaptiveSourceStep select) k (project t)
  have hFg:∀z∈D,good (F z.1):=by
    intro z hz
    exact run_good _ validState (adaptive_good select hselect) (adaptive_valid select hselect)
      k (project z.1) (hstate z hz)
  have hlocal:∀z∈D,C z.1→1/2≤prob (F z.1) (fun t=>r/6≤hi t/lo t):=by
    intro z hz hC
    obtain ⟨hL,hsmall⟩:=hwitness z hz hC
    have hw:=actual_continuation_half select hselect k (project z.1) (hstate z hz)
      (witness z.1) r hr hsmall
    refine hw.trans (prob_mono _ (hFg z hz) _ _ ?_)
    intro t ht henergy
    obtain ⟨hA,hAe'⟩:=hanchor z hz hC
    have hAe:=hAe'.trans (actual_continuation_factor_mono select hselect k
      (project z.1) (hstate z hz) (anchor z.1) t ht)
    obtain ⟨hl,hb⟩:=hspectral z hz t ht
    exact actual_factor_condition_witness L t.1 (witness z.1) (anchor z.1)
      (lo t.1) (hi t.1) r hr hL henergy hA hAe hl hb
  have hJ:=prob_bind_lower D hD F hFg C (fun t=>r/6≤hi t/lo t) (1/2) hlocal
  exact (show (1-Real.exp (-1))/2≤prob D C*(1/2) by linarith).trans hJ

/-- The actual q and replication count required by the preceding endpoint. -/
theorem exact_amplification_parameters (r:ℕ)(hr:1≤r):
    let q:=4/((r:ℝ)^2*((r:ℝ)+1)^2)
    0≤q∧q≤1∧1≤(((r+1)^4:ℕ):ℝ)*q:=by
  dsimp only
  have hr1:1≤(r:ℝ):=by exact_mod_cast hr
  have hr0:0<(r:ℝ):=by linarith
  have hden:0<(r:ℝ)^2*((r:ℝ)+1)^2:=by positivity
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_one hden).2
    have h1:1≤(r:ℝ)^2:=one_le_pow₀ hr1
    have h2:4≤((r:ℝ)+1)^2:=by nlinarith [sq_nonneg ((r:ℝ)-1)]
    simpa using (mul_le_mul h1 h2 (by norm_num:0≤(4:ℝ)) (sq_nonneg (r:ℝ)))
  · push_cast
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hden).2
    rw [one_mul]
    have hde:(r:ℝ)^2*((r:ℝ)+1)^2≤((r:ℝ)+1)^4:=by
      calc
        _ ≤ ((r:ℝ)+1)^2*((r:ℝ)+1)^2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = _ := by ring
    linarith [hde,show 0≤((r:ℝ)+1)^4 by positivity]

#print axioms adaptive_moment
#print axioms actual_continuation_expect
#print axioms actual_continuation_half
#print axioms actual_continuation_factor_mono
#print axioms actual_factor_condition_witness
#print axioms actual_global_condition_probability
#print axioms actual_global_from_prefix
#print axioms exact_amplification_parameters
end
end AC2
