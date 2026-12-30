import SmartPlanarLegendreClosure
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartMatrixLimit SmartCILAssembly SmartRealCompactness SmartWedgeMinimum SmartCILError SmartCompactSequence SmartLogJetCalculus SmartFundamentalLog SmartTraceCompensation SmartPlanarLegendre SmartPlanarCrossing SmartPlanarRayGeometry SmartPlanarGradientChart SmartPlanarGradientInverse SmartPlanarDerivativeCont SmartPlanarInverseMatrix
set_option linter.unusedSectionVars false
namespace SmartPlanarEllipticScalar
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

def scalarHess (a b t:K):Matrix (K:=K) 2:=mat2 a b b t

theorem scalarHess_sym (a b t:K):Symmetric (scalarHess a b t):=by
  intro i j
  rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;> rfl

def lowerRankOne (s:K):Matrix (K:=K) 2:=mat2 0 0 0 s

theorem lowerRankOne_psd (s:K)(hs:0≤s):PSD (lowerRankOne s):=by
  constructor
  · intro i j
    rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl <;> rfl
  · intro v
    rw [bilin2]
    change 0*(v 0*v 0)+(0+0)*(v 0*v 1)+s*(v 1*v 1)≥0
    have h:=OrderedRing.mul_nonneg hs (square_nonnegative (v 1))
    grind

theorem lowerRankOne_trace (s:K):tr (lowerRankOne s)=s:=by
  unfold tr; simp only [sumV]
  change 0+0+s=s;grind

theorem scalarHess_sub (a b t u:K):
    matSub (scalarHess a b u) (lowerRankOne (u-t))=scalarHess a b t:=by
  funext i j
  rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl
  · change a-0=a;grind
  · change b-0=b;grind
  · change b-0=b;grind
  · change u-(u-t)=t;grind

def EllipticH1 (F:Matrix (K:=K) 2→K)(lam Lam:K):Prop:=
  ∀M N,Symmetric M→PSD N→
    lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N

theorem scalar_slope (F:Matrix (K:=K) 2→K)(lam Lam:K)(hH1:EllipticH1 F lam Lam)
    (a b t u:K)(htu:t≤u):
    lam*(u-t)≤F (scalarHess a b t)-F (scalarHess a b u)∧
      F (scalarHess a b t)-F (scalarHess a b u)≤Lam*(u-t) := by
  have h:=hH1 (scalarHess a b u) (lowerRankOne (u-t))
    (scalarHess_sym a b u) (lowerRankOne_psd _ (by grind))
  rwa [scalarHess_sub,lowerRankOne_trace] at h

theorem scalar_strict_decrease (F:Matrix (K:=K) 2→K)(lam Lam:K)
    (hl:0<lam)(hH1:EllipticH1 F lam Lam)(a b t u:K)(htu:t<u):
    F (scalarHess a b u)<F (scalarHess a b t) := by
  have h:=scalar_slope F lam Lam hH1 a b t u (by grind)
  have hh:=OrderedRing.mul_pos hl (show 0<u-t by grind)
  grind

theorem scalar_cont_from_H1 (F:Matrix (K:=K) 2→K)(lam Lam:K)
    (hl:0<lam)(hLe:lam≤Lam)(hH1:EllipticH1 F lam Lam)(a b:K):
    ScalarCont (fun t=>F (scalarHess a b t)) := by
  intro t ε he
  have hLam:0<Lam:=by grind
  let δ:=ε*Lam⁻¹/2
  have hδ:0<δ:=by
    unfold δ
    have h:=OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hLam)
    grind
  have hCan:Lam*Lam⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hprod:Lam*δ=ε/2:=by
    unfold δ
    calc
      _=(ε/2)*(Lam*Lam⁻¹):=by grind
      _=ε/2:=by rw [hCan];grind
  refine ⟨δ,hδ,?_⟩
  intro u hu
  unfold Near at hu ⊢
  by_cases htu:t≤u
  · have hh:=scalar_slope F lam Lam hH1 a b t u htu
    have hm:=OrderedRing.mul_le_mul_of_nonneg_left (show u-t≤δ by grind) (show 0≤Lam by grind)
    have hp:=OrderedRing.mul_nonneg (show 0≤lam by grind) (show 0≤u-t by grind)
    grind
  · have hh:=scalar_slope F lam Lam hH1 a b u t (by grind)
    have hm:=OrderedRing.mul_le_mul_of_nonneg_left (show t-u≤δ by grind) (show 0≤Lam by grind)
    have hp:=OrderedRing.mul_nonneg (show 0≤lam by grind) (show 0≤t-u by grind)
    grind

theorem scalar_zero_unique (F:Matrix (K:=K) 2→K)(lam Lam:K)
    (hl:0<lam)(hH1:EllipticH1 F lam Lam)(a b t u:K)
    (ht:F (scalarHess a b t)=0)(hu:F (scalarHess a b u)=0):t=u := by
  by_cases he:t=u
  · exact he
  · by_cases h:t<u
    · have hh:=scalar_strict_decrease F lam Lam hl hH1 a b t u h;grind
    · have hh:=scalar_strict_decrease F lam Lam hl hH1 a b u t (by grind);grind

theorem scalar_zero_exists (sup:SupExists (K:=K))(F:Matrix (K:=K) 2→K)(lam Lam:K)
    (hl:0<lam)(hLe:lam≤Lam)(hH1:EllipticH1 F lam Lam)(a b:K):
    ∃t,F (scalarHess a b t)=0 := by
  let c:=F (scalarHess a b 0)
  let d:K:=(maxAbs c+1)*lam⁻¹
  have hC:0≤maxAbs c∧-maxAbs c≤c∧c≤maxAbs c:=by unfold maxAbs;split <;> grind
  have hd:0<d:=by
    unfold d
    exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hl)
  have hc:lam*lam⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hprod:lam*d=maxAbs c+1:=by
    unfold d
    calc
      _=(maxAbs c+1)*(lam*lam⁻¹):=by grind
      _=_:=by rw [hc];grind
  have hL:=scalar_slope F lam Lam hH1 a b (-d) 0 (by grind)
  have hR:=scalar_slope F lam Lam hH1 a b 0 d (by grind)
  have hpos:0<F (scalarHess a b (-d)):=by change lam*(0-(-d))≤F (scalarHess a b (-d))-c ∧ _ at hL;grind
  have hneg:F (scalarHess a b d)<0:=by change lam*(d-0)≤c-F (scalarHess a b d) ∧ _ at hR;grind
  obtain ⟨t,_,_,ht,_⟩:=sup_positive_zero sup _ (scalar_cont_from_H1 F lam Lam hl hLe hH1 a b) (-d) d (by grind) hpos hneg
  exact ⟨t,ht⟩

/-- Exact scalar solvability of the remaining Hessian entry in any fixed
orthonormal coordinate frame. This is an algebraic/ODE reduction, not a
claim of complete viscosity ODE regularity. -/
theorem scalar_hessian_solver (sup:SupExists (K:=K))(F:Matrix (K:=K) 2→K)(lam Lam:K)
    (hl:0<lam)(hLe:lam≤Lam)(hH1:EllipticH1 F lam Lam):
    ∃solve:K→K→K,∀a b t,F (scalarHess a b t)=0↔t=solve a b := by
  classical
  let solve:K→K→K:=fun a b=>Classical.choose (scalar_zero_exists sup F lam Lam hl hLe hH1 a b)
  have hsolve:∀a b,F (scalarHess a b (solve a b))=0:=fun a b=>Classical.choose_spec (scalar_zero_exists sup F lam Lam hl hLe hH1 a b)
  refine ⟨solve,?_⟩
  intro a b t
  constructor
  · intro ht;exact scalar_zero_unique F lam Lam hl hH1 a b t (solve a b) ht (hsolve a b)
  · intro ht;rw [ht];exact hsolve a b

local instance : NatCast K := Semiring.natCast

theorem scalar_root_lip (sup:SupExists (K:=K))(F:Matrix (K:=K) 2→K)(lam Lam:K)
    (hl:0<lam)(hLe:lam≤Lam)(hH1:EllipticH1 F lam Lam)
    (a b a' b' t u d:K)(hd:0≤d)
    (ha:Bound d (a-a'))(hb:Bound d (b-b'))
    (ht:F (scalarHess a b t)=0)(hu:F (scalarHess a' b' u)=0):
    Bound (4*(d*Lam)*lam⁻¹) (t-u) := by
  have hMat:∀i j,Bound d (scalarHess a b t i j-scalarHess a' b' t i j):=by
    intro i j
    rcases fin2_cases i with rfl|rfl <;> rcases fin2_cases j with rfl|rfl
    · exact ha
    · exact hb
    · exact hb
    · change Bound d (t-t);unfold Bound;grind
  have hF:=operator_entry_lipschitz sup F lam Lam hl hLe hH1
    (scalarHess a b t) (scalarHess a' b' t) (scalarHess_sym a b t) (scalarHess_sym a' b' t) d hd hMat
  rw [ht] at hF
  have hcast:((2:Nat):K)=(2:K):=by
    rw [show (2:Nat)=Nat.succ (Nat.succ 0) by rfl,Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  rw [hcast] at hF
  have hF':Bound (4*(d*Lam)) (F (scalarHess a' b' t)):=by unfold Bound at *;grind
  have hi:0<lam⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hl
  have hc:lam*lam⁻¹=1:=Field.mul_inv_cancel (by grind)
  have h0:0≤4*(d*Lam)*lam⁻¹:=by
    have h1:=OrderedRing.mul_nonneg hd (show 0≤Lam by grind)
    have h2:=OrderedRing.mul_nonneg (show (0:K)≤4 by grind) h1
    exact OrderedRing.mul_nonneg h2 (by grind)
  unfold Bound at hF' ⊢
  by_cases htu:t≤u
  · have hs:=scalar_slope F lam Lam hH1 a' b' t u htu
    rw [hu] at hs
    have hB:lam*(u-t)≤4*(d*Lam):=by grind
    have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hB (show 0≤lam⁻¹ by grind)
    have he:lam*(u-t)*lam⁻¹=u-t:=by
      calc
        _=(u-t)*(lam*lam⁻¹):=by grind
        _=u-t:=by rw [hc];grind
    rw [he] at hmul
    grind
  · have hs:=scalar_slope F lam Lam hH1 a' b' u t (by grind)
    rw [hu] at hs
    have hB:lam*(t-u)≤4*(d*Lam):=by grind
    have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hB (show 0≤lam⁻¹ by grind)
    have he:lam*(t-u)*lam⁻¹=t-u:=by
      calc
        _=(t-u)*(lam*lam⁻¹):=by grind
        _=t-u:=by rw [hc];grind
    rw [he] at hmul
    grind

theorem scalar_hessian_solver_lip (sup:SupExists (K:=K))(F:Matrix (K:=K) 2→K)(lam Lam:K)
    (hl:0<lam)(hLe:lam≤Lam)(hH1:EllipticH1 F lam Lam):
    ∃solve:K→K→K,
      (∀a b t,F (scalarHess a b t)=0↔t=solve a b)∧
      (∀a b a' b' d,0≤d→Bound d (a-a')→Bound d (b-b')→
        Bound (4*(d*Lam)*lam⁻¹) (solve a b-solve a' b')) := by
  obtain ⟨solve,hsolve⟩:=scalar_hessian_solver sup F lam Lam hl hLe hH1
  refine ⟨solve,hsolve,?_⟩
  intro a b a' b' d hd ha hb
  exact scalar_root_lip sup F lam Lam hl hLe hH1 a b a' b' (solve a b) (solve a' b') d hd ha hb
    ((hsolve _ _ _).mpr rfl) ((hsolve _ _ _).mpr rfl)

#print axioms scalar_hessian_solver_lip
#print axioms scalar_hessian_solver
end SmartPlanarEllipticScalar
