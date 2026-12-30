import scripts.DefectActualTwoStarMean
import scripts.DefectActualRestoreRootWard
/-! Put the generic rank-one restoration on the actual two-root sampling
law. Root #2 is uniform even after fixing all marks (order and remote
edges) of root #1. The final chart restriction can depend on everything. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualTwoStarMean Vu.DefectActualStarSurgery Vu.DefectActualRemoteRemainderMoment
  Vu.DefectActualRestoreRootWard Vu.DefectActualRegularSwitchLaw
namespace Vu.DefectActualTwoRootRestoreMean
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
variable (G:Graph N d)
def pairChart:Coordinates G 2≃RootMark G×RootMark G:=(groupEquiv G 2).trans (finTwoArrowEquiv _)
theorem pair_law (F:RootMark G→RootMark G→ℝ):
    (𝔼 e:Coordinates G 2,F (pairChart G e).1 (pairChart G e).2)=𝔼 a:RootMark G,𝔼 b:RootMark G,F a b:=by
  rw [Fintype.expect_equiv (pairChart G) _ (fun p=>F p.1 p.2) (fun _=>rfl),Vu.DefectActualAnchorSeparation.prod_expect]
theorem root_law (hN:0<N) (hd:0<d) (F:Fin N→ℝ):(𝔼 b:RootMark G,F b.1)=𝔼 u:Fin N,F u:=by
  have pre(u:Fin N):Fintype.card (Fin d ≃ G.val.neighborSet u)=d.factorial:=by
    let E:Fin d≃G.val.neighborSet u:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,G.property.degree_eq])
    rw [Fintype.card_equiv E,Fintype.card_fin]
  let c:=d.factorial*(Fintype.card (OrientedEdge G))^d
  have hc:c≠0:=by dsimp [c];rw [orientedEdge_card];positivity
  have hs:(∑ b:RootMark G,F b.1)=(c:ℝ)*∑u:Fin N,F u:=by
    dsimp only [RootMark]
    simp only [Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,pre,Fintype.card_fun,Fintype.card_fin]
    rw [Finset.mul_sum]
  have hc':Fintype.card (RootMark G)=N*c:=by
    simp only [RootMark,Fintype.card_sigma,Fintype.card_prod,pre,Fintype.card_fun,Fintype.card_fin,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,c];rfl
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,hs,hc',Fintype.card_fin,show ((N*c:ℕ):ℝ)=(N:ℝ)*(c:ℝ) from Nat.cast_mul N c,mul_comm (N:ℝ) (c:ℝ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast hc)

def own (a:RootMark G):Set (Fin N):={a.1}
def nbr (a:RootMark G) (i:Fin d):((own G a)ᶜ:Set (Fin N)):=⟨(a.2.1 i).val,(a.2.1 i).property.ne.symm⟩
def proj (E:RootMark G→RootMark G→Prop) (a:RootMark G) (u:Fin N):Prop:=∃b:RootMark G,b.1=u ∧ E a b
def response (z:ℂ) (E:RootMark G→RootMark G→Prop) (i k:Fin d) (a b:RootMark G):ℝ:=
  if E a b then Vu.DefectActualRestoreRootWard.score G (own G a) z (nbr G a i) (nbr G a k) (proj G E a) b.1 else 0
theorem actual (hN:0<N) (hd:0<d) (z:ℂ) (hz:0<z.im) (E:RootMark G→RootMark G→Prop) (i k:Fin d)
    (δ B:ℝ) (he:∀a:RootMark G,∀w:((own G a)ᶜ:Set (Fin N)),proj G E a w.val→
      ‖green (principal G (own G a)) z (nbr G a i) w‖≤δ ∧ ‖(green (principal G (own G a)) z w w)⁻¹‖≤B):
    (𝔼 t:Coordinates G 2,response G z E i k (pairChart G t).1 (pairChart G t).2)≤
      (δ*B)^2*(𝔼 a:RootMark G,(green (principal G (own G a)) z (nbr G a k) (nbr G a k)).im/z.im/(N:ℝ)):=by
  rw [pair_law,Finset.mul_expect]
  apply Finset.expect_le_expect;intro a _
  let F:=Vu.DefectActualRestoreRootWard.score G (own G a) z (nbr G a i) (nbr G a k) (proj G E a)
  have non(u:Fin N):0≤F u:=by
    unfold F Vu.DefectActualRestoreRootWard.score
    split <;> first | exact le_rfl | (split <;> positivity)
  have hu:=Finset.expect_le_expect (s:=Finset.univ) (fun b _=>show response G z E i k a b≤F b.1 by
    by_cases h:E a b
    · simp only [response,if_pos h];rfl
    · simp only [response,if_neg h];exact non _)
  rw [root_law G hN hd F] at hu
  exact hu.trans (Vu.DefectActualRestoreRootWard.actual G (own G a) z hz (nbr G a i) (nbr G a k) (proj G E a) δ B (he a))
#print axioms root_law
#print axioms actual
end Vu.DefectActualTwoRootRestoreMean
