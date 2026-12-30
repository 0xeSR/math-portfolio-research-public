import SmartNetworkLiteralResistance
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkRigid SmartNetworkRigidReverse SmartNetworkRigidityZero SmartNetworkDense SmartNetworkFeasible SmartNetworkSegments SmartNetworkSegmentFamily SmartNetworkAugment SmartNetworkIntegral SmartNetworkN SmartNetworkF SmartNetworkGlue SmartNetworkGeometry SmartNetworkGeometricUnion SmartNetworkAllImages SmartNetworkDirichletMatrix SmartNetworkDirichletGraph SmartNetworkLiteralResistance
set_option linter.unusedSectionVars false
namespace SmartNetworkLiteralCriterion
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][CompleteOrder K]

noncomputable def literalRadius {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}
    (hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))
    (ell:Vec (K:=K) n→Vec (K:=K) n→K):K:=
  (edgeBudget ell G-networkE hp G phi)*dirichletInverse G.G G.positive G.geometry.reachBoundary G.point G.point

theorem literalRadius_eq {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}
    (hp:U p)(G:PointNetwork U p)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))
    (ell:Vec (K:=K) n→Vec (K:=K) n→K):
    literalRadius hp G phi ell=radiusSq hp G phi ell := by
  unfold literalRadius radiusSq
  rw [networkR_is_inverse_diagonal hp G phi]

def LiteralTiny {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}
    (hp:U p)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))(ell:Vec (K:=K) n→Vec (K:=K) n→K):Prop:=
  ∀δ:K,0<δ→∃G:PointNetwork U p,literalRadius hp G phi ell<δ

theorem literalTiny_iff {n d:Nat}{U:Vec (K:=K) n→Prop}{p:Vec (K:=K) n}
    (hp:U p)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))(ell:Vec (K:=K) n→Vec (K:=K) n→K):
    LiteralTiny hp phi ell↔Tiny hp phi ell := by
  unfold LiteralTiny Tiny
  simp only [literalRadius_eq]

def LiteralPdata {n d:Nat}(U:Vec (K:=K) n→Prop)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))
    (rho:Vec (K:=K) n→K):Prop:=
  ∀p (hp:U p),LiteralTiny hp phi (arcUpperIntegral rho)∧
    ∀s:K,0<s→s<rho p→LiteralTiny hp phi (arcUpperIntegral (raised rho s))

theorem literalPdata_iff {n d:Nat}(U:Vec (K:=K) n→Prop)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))
    (rho:Vec (K:=K) n→K):LiteralPdata U phi rho↔Pdata U phi rho := by
  unfold LiteralPdata Pdata
  simp only [literalTiny_iff]

def LiteralReconstruct {n d:Nat}(U:Vec (K:=K) n→Prop)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))
    (rho:Vec (K:=K) n→K)(u:Vec (K:=K) n→Vec (K:=K) (d+1)):Prop:=
  ∀p (hp:U p),∀G:PointNetwork U p,∀ε:K,0<ε→
    literalRadius hp G phi (arcUpperIntegral rho)<ε*ε→distSq (u p) (center hp G phi)<ε*ε

theorem literalReconstruct_iff {n d:Nat}(U:Vec (K:=K) n→Prop)(phi:Vec (K:=K) n→Vec (K:=K) (d+1))
    (rho:Vec (K:=K) n→K)(u:Vec (K:=K) n→Vec (K:=K) (d+1)):
    LiteralReconstruct U phi rho u↔Reconstruct U phi rho u := by
  unfold LiteralReconstruct Reconstruct
  simp only [literalRadius_eq]

/-- Any two boundary extensions with the local slope bound agree on the
entire closure, not merely among maps already assumed tight. -/
theorem literal_bound_unique {n d:Nat}(U:Vec (K:=K) n→Prop)
    (phi:Vec (K:=K) n→Vec (K:=K) (d+1))(rho:Vec (K:=K) n→K)(L:K)(hL:0≤L)
    (hrho:∀x,U x→rho x≤L)(hP:LiteralPdata U phi rho)
    (u v:Vec (K:=K) n→Vec (K:=K) (d+1))(Lu Lv:Vec (K:=K) n→K)(C D:K)
    (hC:0≤C)(hD:0≤D)(huG:GlobalLip (Closure U) u C)(hvG:GlobalLip (Closure U) v D)
    (hub:∀x,Boundary U x→u x=phi x)(hvb:∀x,Boundary U x→v x=phi x)
    (hu:∀x,U x→ExactLip U u x (Lu x)∧Lu x≤rho x)
    (hv:∀x,U x→ExactLip U v x (Lv x)∧Lv x≤rho x):
    ∀p,Closure U p→u p=v p := by
  intro p hp
  by_cases hU:U p
  · have huB:∀G:PointNetwork U p,Ball (center hU G phi) (radiusSq hU G phi (arcUpperIntegral rho)) (u p):=
      (point_test_iff_balls hU phi (arcUpperIntegral rho) (u p)).mp
        (N_forward U rho L hL hrho phi p (u p) u C hC huG hub rfl Lu
          (fun x hx=>(hu x hx).1) (fun x hx=>(hu x hx).2))
    have hvB:∀G:PointNetwork U p,Ball (center hU G phi) (radiusSq hU G phi (arcUpperIntegral rho)) (v p):=
      (point_test_iff_balls hU phi (arcUpperIntegral rho) (v p)).mp
        (N_forward U rho L hL hrho phi p (v p) v D hD hvG hvb rfl Lv
          (fun x hx=>(hv x hx).1) (fun x hx=>(hv x hx).2))
    exact balls_small_unique (fun G:PointNetwork U p=>center hU G phi)
      (fun G:PointNetwork U p=>radiusSq hU G phi (arcUpperIntegral rho)) (u p) (v p) huB hvB
      ((literalTiny_iff hU phi (arcUpperIntegral rho)).mp ((hP p hU).1))
  · exact (hub p ⟨hp,hU⟩).trans (hvb p ⟨hp,hU⟩).symm

/-- Literal graph inverse-diagonal version of the complete forward
criterion, including uniqueness among every feasible boundary map. -/
theorem all_images_literal_forward {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
    (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
    (phi:Vec (K:=K) (n+1)→Vec (K:=K) (d+1))(rho:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
    (hrho:∀x,U x→0≤rho x∧rho x≤L)(husc:UpperSC U rho)(hphi:GlobalLip (Boundary U) phi L)
    (hF:NetworkFreeTest U (arcUpperIntegral rho) phi)(hP:LiteralPdata U phi rho):
    ∃u:Vec (K:=K) (n+1)→Vec (K:=K) (d+1),∃Lu:Vec (K:=K) (n+1)→K,∃C:K,
      0≤C∧GlobalLip (Closure U) u C∧(∀x,Boundary U x→u x=phi x)∧
      (∀x,U x→ExactLip U u x (Lu x)∧Lu x≤rho x)∧
      TightMap (Closure U) U (Boundary U) u Lu∧LiteralReconstruct U phi rho u∧
      (∀(v:Vec (K:=K) (n+1)→Vec (K:=K) (d+1))(Lv:Vec (K:=K) (n+1)→K)(D:K),0≤D→GlobalLip (Closure U) v D→
        (∀x,Boundary U x→v x=phi x)→(∀x,U x→ExactLip U v x (Lv x)∧Lv x≤rho x)→
        ∀p,Closure U p→u p=v p) := by
  obtain ⟨u,Lu,C,hC,hG,hbd,hU,hT,hR⟩:=all_images_data_forward U hOpen p0 hp0 A B hAB hX phi rho L hL
    hrho husc hphi hF ((literalPdata_iff U phi rho).mp hP)
  refine ⟨u,Lu,C,hC,hG,hbd,hU,hT,(literalReconstruct_iff U phi rho u).mpr hR,?_⟩
  intro v Lv D hD hvG hvb hv
  exact literal_bound_unique U phi rho L hL (fun x hx=>(hrho x hx).2) hP u v Lu Lv C D hC hD hG hvG hbd hvb hU hv

theorem tight_gives_literal_data {n d:Nat}(U:Vec (K:=K) (n+1)→Prop)(hOpen:OpenSet U)
    (p0:Vec (K:=K) (n+1))(hp0:U p0)(A B:K)(hAB:A≤B)(hX:∀x,Closure U x→Cube A B x)
    (u:Vec (K:=K) (n+1)→Vec (K:=K) (d+1))(Lu:Vec (K:=K) (n+1)→K)(L:K)(hL:0≤L)
    (hG:GlobalLip (Closure U) u L)(hU:∀x,U x→ExactLip U u x (Lu x))
    (hT:TightMap (Closure U) U (Boundary U) u Lu):
    (∀x,U x→0≤Lu x∧Lu x≤L)∧UpperSC U Lu∧GlobalLip (Boundary U) u L∧
      NetworkFreeTest U (arcUpperIntegral Lu) u∧LiteralPdata U u Lu∧LiteralReconstruct U u Lu u := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=tight_gives_all_images_data U hOpen p0 hp0 A B hAB hX u Lu L hL hG hU hT
  exact ⟨h1,h2,h3,h4,(literalPdata_iff U u Lu).mpr h5,(literalReconstruct_iff U u Lu u).mpr h6⟩

#print axioms all_images_literal_forward
#print axioms tight_gives_literal_data
#print axioms literal_bound_unique
end SmartNetworkLiteralCriterion
