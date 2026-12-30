import SmartNetworkDirichletGraph
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkDirichletMatrix SmartNetworkDirichletGraph
set_option linter.unusedSectionVars false
namespace SmartNetworkLiteralResistance
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]

/-- Literal effective resistance is now the actual inverse matrix diagonal,
not an arbitrary chosen Green scalar. -/
theorem finite_ball_inverse_diagonal {n m d:Nat}(G:Network (K:=K) n m)
    (hw:∀e,0<G.weight e)(hc:∀i,∃j,G.bdry j∧Reach G i j)
    (p:Fin n)(hp:¬G.bdry p)(f:Fin n→Vec (K:=K) d):
    ∃h,
      0<dirichletInverse G hw hc p p∧
      (∀i,G.bdry i→h i=f i)∧
      (∀v,(∀i,G.bdry i→v i=f i)→vectorEnergy G h≤vectorEnergy G v)∧
      ∀z, (∃v,(∀i,G.bdry i→v i=f i)∧v p=z∧
        vectorEnergy G v=vectorEnergy G h+distSq z (h p)/(dirichletInverse G hw hc p p))∧
      (∀v,(∀i,G.bdry i→v i=f i)→v p=z→
        vectorEnergy G h+distSq z (h p)/(dirichletInverse G hw hc p p)≤vectorEnergy G v) := by
  let g:=fun i=>dirichletInverse G hw hc i p
  have hg:green G p g:=inverse_interior_column_green G hw hc p hp
  let hs:=fun k=>Classical.choose (harmonic_exists G hw hc (fun i=>f i k))
  have hspec:∀k,(∀i,G.bdry i→hs k i=f i k)∧harmonic G (hs k):=
    fun k=>Classical.choose_spec (harmonic_exists G hw hc (fun i=>f i k))
  let h:=fun i k=>hs k i
  have hb:∀i,G.bdry i→h i=f i:=by intro i hi;funext k;exact (hspec k).1 i hi
  have hh:∀k,harmonic G (fun i=>h i k):=fun k=>(hspec k).2
  have hw0:∀e,0≤G.weight e:=fun e=>by have:=hw e;grind
  have hr:=inverse_diagonal_positive G hw hc p hp
  refine ⟨h,hr,hb,?_,?_⟩
  · intro v hv
    rw [vectorEnergy_components,vectorEnergy_components]
    apply sumV_mono
    intro k
    exact harmonic_min G hw0 _ _ (hh k) (fun i hi=>by rw [hv i hi,hb i hi])
  · intro z
    obtain ⟨⟨v,hvb,hvp,hve⟩,hmin⟩:=vector_green_cost G hw hc h hh p hp g hg z
    refine ⟨⟨v,fun i hi=>by rw [hvb i hi,hb i hi],hvp,hve⟩,?_⟩
    intro v hv hvp
    exact hmin v (fun i hi=>by rw [hv i hi,hb i hi]) hvp

theorem positive_cost_radius_unique (D R S:K)(hD:0<D)(hR:0<R)(hS:0<S)
    (he:D/R=D/S):R=S := by
  have hcD:D*D⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hcR:R*R⁻¹=1:=Field.mul_inv_cancel (by grind)
  have hcS:S*S⁻¹=1:=Field.mul_inv_cancel (by grind)
  have h1:=congrArg (fun x=>x*D⁻¹) he
  have h2:R⁻¹=S⁻¹:=by grind
  have h3:=congrArg (fun x=>R*S*x) h2
  grind

theorem distSq_shift_positive {d:Nat}(v:Vec (K:=K) (d+1)):
    0<distSq (fun i=>v i+1) v := by
  have h:=coord_sq_le (fun i=>v i+1) v 0
  change (v 0+1-v 0)*(v 0+1-v 0)≤distSq (fun i=>v i+1) v at h
  grind

variable [CompleteOrder K]
theorem networkR_is_inverse_diagonal {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}
    (hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) (d+1)):
    networkR hp G phi=dirichletInverse G.G G.positive G.geometry.reachBoundary G.point G.point := by
  have hnp:¬G.G.bdry G.point:=by
    intro h
    have hb:Boundary U (G.label G.point):=(G.geometry.bdry _).mp h
    rw [G.pointLabel] at hb
    exact hb.2 hp
  let R:=dirichletInverse G.G G.positive G.geometry.reachBoundary G.point G.point
  obtain ⟨h,hR,hb,hmin,hcost⟩:=finite_ball_inverse_diagonal G.G G.positive G.geometry.reachBoundary G.point hnp
    (fun i=>phi (G.label i))
  have hs:=network_data_spec hp G phi
  have he:h=networkH hp G phi:=vector_minimum_unique G.G G.positive G.geometry.reachBoundary _ h _
    hb hs.2.1 hmin hs.2.2.1
  subst h
  let z:Vec (K:=K) (d+1):=fun i=>center hp G phi i+1
  have hz:0<distSq z (center hp G phi):=distSq_shift_positive _
  obtain ⟨v,hvb,hvp,hve⟩:=(hcost z).1
  obtain ⟨w,hwb,hwp,hwe⟩:=(hs.2.2.2 z).1
  have h1:networkE hp G phi+distSq z (center hp G phi)/networkR hp G phi≤vectorEnergy G.G v:=
    (hs.2.2.2 z).2 v hvb hvp
  have h2:= (hcost z).2 w hwb hwp
  change networkE hp G phi+distSq z (center hp G phi)/R≤vectorEnergy G.G w at h2
  change vectorEnergy G.G v=networkE hp G phi+distSq z (center hp G phi)/R at hve
  have hEq:distSq z (center hp G phi)/networkR hp G phi=distSq z (center hp G phi)/R:=by grind
  exact positive_cost_radius_unique _ _ _ hz hs.1 hR hEq

theorem literal_network_ball_iff {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}
    (hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))
    (ell:Vec (K:=K) n→Vec (K:=K) n→K)(z:Vec (K:=K) (d+1)):
    distSq z (center hp G phi)≤(edgeBudget ell G-networkE hp G phi)*
      dirichletInverse G.G G.positive G.geometry.reachBoundary G.point G.point ↔
    ∃v,(∀i,G.G.bdry i→v i=phi (G.label i))∧v G.point=z∧vectorEnergy G.G v≤edgeBudget ell G := by
  have h:=network_ball_iff hp G phi ell z
  unfold Ball radiusSq at h
  rw [networkR_is_inverse_diagonal hp G phi] at h
  exact h

#print axioms finite_ball_inverse_diagonal
#print axioms networkR_is_inverse_diagonal
#print axioms literal_network_ball_iff
end SmartNetworkLiteralResistance
