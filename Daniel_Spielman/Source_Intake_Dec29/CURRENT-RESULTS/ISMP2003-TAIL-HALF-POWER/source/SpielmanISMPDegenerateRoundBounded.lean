import SpielmanISMPDegenerateRoundDual
namespace ISMPDegenerateRound
open Set Finset Function
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {I E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def values (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ):Set ℝ :=
  {v|∃x:E,feasible A b x ∧ c x=v}

def primalOptForm (A:E→L[ℝ]Y I)(c:E→L[ℝ]ℝ):E→ₗ[ℝ]Y (Option I) where
  toFun d j:=match j with
    | none=>-c d
    | some i=>A d i
  map_add' d e:=by ext j;cases j <;> simp [map_add] <;> ring
  map_smul' t d:=by ext j;cases j <;> simp [map_smul,smul_eq_mul] <;> ring

def optForm (A:E→L[ℝ]Y I)(c:E→L[ℝ]ℝ):E→L[ℝ]Y (Option I):=
  (primalOptForm A c).toContinuousLinearMap

def optRhs (b:Y I)(v:ℝ):Y (Option I):=fun j=>match j with
  | none=>-v
  | some i=>b i

lemma optForm_none(A:E→L[ℝ]Y I)(c:E→L[ℝ]ℝ)(x:E):optForm A c x none= -c x:=rfl
lemma optForm_some(A:E→L[ℝ]Y I)(c:E→L[ℝ]ℝ)(x:E)(i:I):optForm A c x (some i)=A x i:=rfl
lemma optRhs_none(b:Y I)(v:ℝ):optRhs b v none= -v:=rfl
lemma optRhs_some(b:Y I)(v:ℝ)(i:I):optRhs b v (some i)=b i:=rfl

/-- A feasible finite-dimensional LP with bounded objective attains its
supremum, derived from the uniform approximate feasibility repair. -/
theorem feasible_bounded_attains (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)
    (hfeas:∃x:E,feasible A b x)(hb:BddAbove (values A b c)):
    ∃xstar:E,feasible A b xstar ∧ c xstar=sSup (values A b c) ∧
      ∀z:E,feasible A b z→c z≤c xstar:=by
  let opt:=sSup (values A b c)
  have hn:(values A b c).Nonempty:=by obtain ⟨x,hx⟩:=hfeas;exact ⟨c x,x,hx,rfl⟩
  obtain ⟨r,hr,h⟩:=approximate_feasible_correction (optForm A c) (optRhs b opt) 1 (by norm_num)
  obtain ⟨v,hv,hvl⟩:=exists_lt_of_lt_csSup hn (show opt-r<opt by linarith)
  obtain ⟨x,hx,he⟩:=hv
  have happrox (j:Option I):-r≤slack (optForm A c) (optRhs b opt) x j:=by
    cases j with
    | none =>
      simp [slack,optForm_none,optRhs_none]
      linarith
    | some i =>
      change -r≤b i-A x i
      have hh:=hx i
      change 0≤b i-A x i at hh
      linarith
  obtain ⟨z,hz,_⟩:=h x happrox
  have hzf:feasible A b z:=fun i=>hz (some i)
  have hzo:c z≥opt:=by
    have hh:=hz none
    change 0≤ -opt-(-c z) at hh
    linarith
  have hub(w:E)(hw:feasible A b w):c w≤opt:=le_csSup hb ⟨w,hw,rfl⟩
  have hze:c z=opt:=le_antisymm (hub z hzf) hzo
  refine ⟨z,hzf,hze,?_⟩
  intro w hw
  rw [hze]
  exact hub w hw

/-- The actual deterministic δ extension in its unconditioned LP form:
feasibility and bounded objective are the only LP assumptions. -/
theorem extended_delta_bounded_feasible (A:E→L[ℝ]Y I)(b:Y I)(c:E→L[ℝ]ℝ)
    (hfeas:∃x:E,feasible A b x)(hb:BddAbove (values A b c)):
    let opt:=sSup (values A b c)
    0<extendedDelta A b c opt ∧ extendedDelta A b c opt≤1 ∧
    ∀x:E,feasible A b x→ opt-c x<extendedDelta A b c opt→
      feasible A b (actualChoice A b c x)∧c (actualChoice A b c x)=opt:=by
  obtain ⟨xstar,hx,hval,hopt⟩:=feasible_bounded_attains A b c hfeas hb
  dsimp only
  rw [←hval]
  exact extended_delta_from_attained_optimum A b c xstar hx hopt

#print axioms feasible_bounded_attains
#print axioms extended_delta_bounded_feasible
end
end ISMPDegenerateRound
