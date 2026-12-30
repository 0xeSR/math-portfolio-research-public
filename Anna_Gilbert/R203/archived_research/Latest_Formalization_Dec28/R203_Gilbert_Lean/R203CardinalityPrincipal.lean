import R203EdgeLists
open Lean.Grind GilbertQ8 GilbertQ8Sharp GilbertQ7Core R203Edges
set_option linter.unusedSectionVars false
namespace R203Cardinality
section Field
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K := Semiring.natCast
def expansionActual {n:Nat}(G:Graph n)(α:K):Prop :=
  ∀ U:Fin n→Bool, α*minK ((subsetList U).length:K) ((n:K)-((subsetList U).length:K))≤((boundaryList G U).length:K)

theorem expansion_equiv {n:Nat}(G:Graph n)(α:K):expansionActual G α ↔ expansion G α := by
  unfold expansionActual expansion
  constructor
  · intro h U hu
    have hh:=h U
    rw [←volume_actual_card,←boundary_actual_edges] at hh
    have hv:volume (K:=K) U≤(n:K)-volume U:=by grind
    unfold minK at hh
    rw [if_pos hv] at hh
    exact hh
  · intro h U
    rw [←volume_actual_card,←boundary_actual_edges]
    unfold minK
    by_cases hv:volume (K:=K) U≤(n:K)-volume U
    · rw [if_pos hv]
      exact h U (by grind)
    · rw [if_neg hv]
      have hc:2*volume (K:=K) (fun u=> !U u)≤(n:K):=by rw [volume_compl];grind
      have hh:=h (fun u=> !U u) hc
      rwa [volume_compl,boundary_symm] at hh

noncomputable def meanDefect {n:Nat}(G:Graph n)(hG:connected G):K:=
  sumFin (fun x=>sumFin (fun y=>sumFin (fun z=>sumFin (fp (fun u v=>(dist G hG u v:K)) x y z))))/(n:K)^4

theorem manuscript_actual_edges {n:Nat}(G:Graph n)(hG:connected G)(hn:0<n)(α:K)
    (ha:0<α)(he:expansionActual G α):
    meanDefect G hG≤3*((edgeList G).length:K)/((n:K)*α) := by
  have h:=expander_bound_incidence G hG hn α ha ((expansion_equiv G α).mp he)
  rw [incidence_actual_edges] at h
  have htwo:(2:K)≠0:=by grind
  have hc:=Field.mul_inv_cancel htwo
  have hh:2*((edgeList G).length:K)/2=((edgeList G).length:K):=by
    rw [show 2*((edgeList G).length:K)/2=((edgeList G).length:K)*(2*(2:K)⁻¹) by grind,hc]
    grind
  rw [hh] at h
  exact h

theorem manuscript_actual_degree {n:Nat}(G:Graph n)(hG:connected G)(hn:0<n)(d α:K)
    (ha:0<α)(hd:∀u,((neighborList G u).length:K)≤d)(he:expansionActual G α):
    meanDefect G hG≤3*d/(2*α) := by
  have hd':∀u,degree (K:=K) G u≤d:=by intro u;rw [degree_actual_card];exact hd u
  exact expander_avg_fp_half G hG hn d α ha hd' ((expansion_equiv G α).mp he)
theorem manuscript_edge_degree_chain {n:Nat}(G:Graph n)(hn:0<n)(d α:K)
    (ha:0<α)(hd:∀u,((neighborList G u).length:K)≤d):
    3*((edgeList G).length:K)/((n:K)*α)≤3*d/(2*α) := by
  have hd:∀u,degree (K:=K) G u≤d:=by intro u;rw [degree_actual_card];exact hd u
  have htne:(2:K)≠0:=by grind
  have hc:=Field.mul_inv_cancel htne
  have heq:incidence (K:=K) G/2=((edgeList G).length:K):=by
    rw [incidence_actual_edges]
    rw [show 2*((edgeList G).length:K)/2=((edgeList G).length:K)*(2*(2:K)⁻¹) by grind,hc]
    grind
  rw [←heq]
  have hd':incidence (K:=K) G≤(n:K)*d := by
    unfold incidence
    have h:=sumFin_mono (fun u=>degree (K:=K) G u) (fun _=>d) hd
    rwa [sumFin_const] at h
  have hnK:(0:K)<(n:K) := by
    cases n with
    | zero=>omega
    | succ n=>
      rw [Semiring.natCast_succ]
      have h:0≤(n:K):=by simpa only [Semiring.natCast_zero] using (natCast_le (K:=K) (Nat.zero_le n))
      grind
  have hp:(0:K)<(n:K)*α:=OrderedRing.mul_pos hnK ha
  have htwo:0<(2:K):=by grind
  have hαne:α≠0:=by grind
  have hnne:(n:K)≠0:=by grind
  have h2ne:(2:K)≠0:=by grind
  have hpne:((n:K)*α)≠0:=by grind
  have h2ane:((2:K)*α)≠0:=by grind
  have hncan:=Field.mul_inv_cancel hnne
  have hαcan:=Field.mul_inv_cancel hαne
  have h2can:=Field.mul_inv_cancel h2ne
  have hpcan:=Field.mul_inv_cancel hpne
  have h2acan:=Field.mul_inv_cancel h2ane
  have h:=mul_le_right hd' (inv_nonneg (2:K) htwo)
  have h':=mul_le_left h (show (0:K)≤3 by grind)
  have h'':=mul_le_right h' (inv_nonneg _ hp)
  simp only [Field.div_eq_mul_inv]
  refine Std.le_trans h'' ?_
  have hcancel:(n:K)*((n:K)*α)⁻¹=α⁻¹ := by
    calc
      _ = ((n:K)*((n:K)*α)⁻¹)*(α*α⁻¹) := by rw [hαcan];grind
      _ = (((n:K)*α)*((n:K)*α)⁻¹)*α⁻¹ := by grind
      _ = _ := by rw [hpcan];grind
  have hcancel2:(2:K)⁻¹*α⁻¹=((2:K)*α)⁻¹:=by
    calc
      _ = ((2:K)⁻¹*α⁻¹)*(((2:K)*α)*((2:K)*α)⁻¹) := by rw [h2acan];grind
      _ = ((2:K)*(2:K)⁻¹)*(α*α⁻¹)*((2:K)*α)⁻¹ := by grind
      _ = _ := by rw [h2can,hαcan];grind
  calc
    _ = (3*d)*((2:K)⁻¹*((n:K)*((n:K)*α)⁻¹)) := by grind
    _ ≤ _ := by rw [hcancel,hcancel2]; exact Std.le_refl _


theorem manuscript_full_chain {n:Nat}(G:Graph n)(hG:connected G)(hn:0<n)(d α:K)
    (ha:0<α)(hd:∀u,((neighborList G u).length:K)≤d)(he:expansionActual G α):
    meanDefect G hG≤3*((edgeList G).length:K)/((n:K)*α) ∧
    3*((edgeList G).length:K)/((n:K)*α)≤3*d/(2*α) :=
  ⟨manuscript_actual_edges G hG hn α ha he,manuscript_edge_degree_chain G hn d α ha hd⟩

end Field

theorem edge_crosses_unique_ball {n:Nat}(G:Graph n)(hG:connected G)(x u v:Fin n)(r s:Nat)
    (hr:(u,v)∈boundaryList G (ball G hG x r))
    (hs:(u,v)∈boundaryList G (ball G hG x s)) : r=s := by
  obtain ⟨ha,_,hr'⟩ := (boundaryList_mem G _ u v).mp hr
  obtain ⟨_,_,hs'⟩ := (boundaryList_mem G _ u v).mp hs
  have huv:=dist_adj G hG u v ha
  have hvu:dist G hG v u≤1:=by rw [dist_symm G hG v u];exact huv
  have h1:=dist_triangle G hG x u v
  have h2:=dist_triangle G hG x v u
  unfold ball at hr' hs'
  by_cases hu:dist G hG x u≤r <;> by_cases hv:dist G hG x v≤r <;> by_cases hu2:dist G hG x u≤s <;> by_cases hv2:dist G hG x v≤s <;> simp_all <;> omega

#print axioms expansion_equiv
#print axioms manuscript_actual_edges
#print axioms manuscript_actual_degree
#print axioms manuscript_full_chain
#print axioms edge_crosses_unique_ball
end R203Cardinality
