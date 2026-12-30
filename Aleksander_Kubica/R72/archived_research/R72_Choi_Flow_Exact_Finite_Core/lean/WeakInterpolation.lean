import SiteBudget
namespace ChoiFlow
open Lean.Grind SyndromeLP
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
variable {I S : Type}

def weakResidual (Ss:List S)(G:Mat I F)(A:S→Mat I F)(N p:F):Mat I F:=
  mSub G (mScale (1/(N*p)) (mSum Ss A))
def weakContribution (A B:Mat I F)(N p:F):Mat I F:=
  mAdd (mScale ((1-p)/(N*p)) A) (mScale (p/(N*p)) B)
def weakStage (Ss:List S)(G:Mat I F)(A B:S→Mat I F)(N p:F):Mat I F:=
  mAdd (weakResidual Ss G A N p) (mSum Ss (fun s=>weakContribution (A s) (B s) N p))

/-- Literal weak-jump catalytic Choi interpolation:
the active mass is A/(Np), yet the actual output increment
is exactly (B−A)/N, all supports simultaneously. -/
theorem weak_stage_exact_increment (Ss:List S)(G:Mat I F)(A B:S→Mat I F)(N p:F)
    (hN:N≠0)(hp:p≠0):
    weakStage Ss G A B N p=
      mAdd G (mScale (1/N) (mSub (mSum Ss B) (mSum Ss A))):=by
  funext i j
  unfold weakStage weakResidual weakContribution mAdd mSub mScale mSum
  dsimp only
  have he:sumOver Ss (fun s=>(1-p)/(N*p)*A s i j+p/(N*p)*B s i j)=
    (1-p)/(N*p)*sumOver Ss (fun s=>A s i j)+p/(N*p)*sumOver Ss (fun s=>B s i j):=by
    rw [sum_add,sum_mul_left,sum_mul_left]
  rw [he]
  have hNp:N*p≠0:=by grind
  grind

theorem weak_stage_psd (L:List I)(Ss:List S)(G:Mat I F)(A B:S→Mat I F)(N p:F)
    (hN:0<N)(hp:0<p)(hp':p≤1)
    (hA:∀ s∈Ss,PSD L (A s))(hB:∀ s∈Ss,PSD L (B s))
    (hResidual:PSD L (weakResidual Ss G A N p)):
    PSD L (weakStage Ss G A B N p):=by
  unfold weakStage
  apply psd_add L _ _ hResidual
  apply psd_sum;intro s hs
  unfold weakContribution
  have h1:0<N*p:=Lean.Grind.OrderedRing.mul_pos hN hp
  have h2:0≤(1-p)/(N*p):=by
    have hh:0≤(N*p)⁻¹:=by
      by_cases h:0≤(N*p)⁻¹
      · exact h
      · have h:=Lean.Grind.OrderedRing.mul_nonneg (show 0≤N*p by grind) (show 0≤ -(N*p)⁻¹ by grind);grind
    have hh2:=Lean.Grind.OrderedRing.mul_nonneg (show 0≤1-p by grind) hh
    grind
  have h3:0≤p/(N*p):=by
    have hi:0≤N⁻¹:=by
      by_cases h:0≤N⁻¹
      · exact h
      · have h:=Lean.Grind.OrderedRing.mul_nonneg (show 0≤N by grind) (show 0≤ -N⁻¹ by grind);grind
    have hNp:N*p≠0:=by grind
    have he:p/(N*p)=N⁻¹:=by grind
    rw [he];exact hi
  exact psd_add L _ _ (psd_scale L _ _ (hA s hs) h2) (psd_scale L _ _ (hB s hs) h3)

/-- The exact weak jump no-event coefficient and unconditional
expected cost of N equal stages. The parameter r is sqrt(1-p),
represented without analytic square-root axioms. -/
theorem weak_jump_ratio (r:F)(hr:0<r)(hr':r<1):
    (1-r)/(1-r*r)=1/(1+r):=by
  have h1:0<1-r:=by grind
  have h2:0<1+r:=by grind
  have h3:=Lean.Grind.OrderedRing.mul_pos h1 h2
  have h4:1-r*r≠0:=by grind
  have h5:1+r≠0:=by grind
  grind

theorem weak_jump_explicit_slack (s:F)(hs:0<s)(hs':s<1):
    0<1-s*s∧1-s*s<1∧2*s*((1-s)/(1-s*s))<1:=by
  have hp:=Lean.Grind.OrderedRing.mul_pos (show 0<1-s by grind) (show 0<1+s by grind)
  have hq:=Lean.Grind.OrderedRing.mul_pos hs hs
  refine ⟨by grind,by grind,?_⟩
  rw [weak_jump_ratio s hs hs']
  have hz:1+s≠0:=by grind
  have hInv:(1+s)*(1+s)⁻¹=1:=by grind
  have hi:0<(1+s)⁻¹:=by
    by_cases h:0<(1+s)⁻¹
    · exact h
    · have h':0≤ -(1+s)⁻¹:=by grind
      have hh:=Lean.Grind.OrderedRing.mul_nonneg (show 0≤1+s by grind) h'
      have he:(1+s)* -(1+s)⁻¹= -1:=by grind
      rw [he] at hh;grind
  have h:=Lean.Grind.OrderedRing.mul_pos (show 0<1-s by grind) hi
  grind

theorem repeated_weak_expected_cost (N p d mass:F)(hN:N≠0)(hp:p≠0):
    N*(d*(mass/(N*p)))=(d/p)*mass:=by
  have h:N*p≠0:=by grind
  grind

/-- Exact same-budget slack arithmetic, including the factor-four
regularize/unregularize overhead, with the chosen weak parameter.
No claim that the physical purification construction is formalized. -/
theorem same_budget_slack (s eps a:F)(hs:0<s)(hs':s<1)(he:0≤eps)(_he':eps≤1)(ha:0≤a)
    (hOver:4*eps≤(1-2*s*((1-s)/(1-s*s)))*a):
    2*s*(1-eps)*((1-s)/(1-s*s))*a+4*eps≤a:=by
  have h:=weak_jump_explicit_slack s hs hs'
  have hp:1-s*s≠0:=by grind
  have r:=weak_jump_ratio s hs hs'
  rw [r] at hOver ⊢
  have hi:0≤(1+s)⁻¹:=by
    by_cases h:0≤(1+s)⁻¹
    · exact h
    · have h:=Lean.Grind.OrderedRing.mul_nonneg (show 0≤1+s by grind) (show 0≤ -(1+s)⁻¹ by grind)
      grind
  have hp:=Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg (show 0≤s by grind) he) hi) ha
  grind

#print axioms weak_stage_exact_increment
#print axioms weak_stage_psd
#print axioms weak_jump_explicit_slack
#print axioms same_budget_slack
end ChoiFlow
