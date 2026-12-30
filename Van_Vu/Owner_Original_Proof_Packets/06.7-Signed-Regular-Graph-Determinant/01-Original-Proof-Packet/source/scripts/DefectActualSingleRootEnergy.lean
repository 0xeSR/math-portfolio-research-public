import scripts.DefectActualObservedStarMoment
import scripts.DefectActualBondSelfEnergy
import scripts.DefectActualTwoRootRestoreMean
/-! Eliminate the uniform auxiliary edge marks and the arbitrary order
of a single old root's neighbors. A sharp bound for the canonical
chart entries controls the actual unordered one-root principal kernel. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualStarMomentTransport Vu.DefectActualNativeFlipScore
  Vu.DefectActualTwoRootRestoreMean Vu.DefectActualTwoStarMean Vu.DefectActualStarRestrictedAdjacency
  Vu.DefectActualStarLabels Vu.DefectActualCavityPivot Vu.DefectActualBicyclicFlux
namespace Vu.DefectActualSingleRootEnergy
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def order (d:ℕ):Fin d ≃ Fin 1×Fin d where
  toFun k:=(0,k)
  invFun p:=p.2
  left_inv _:=rfl
  right_inv _:=Prod.ext (Subsingleton.elim _ _) rfl
def energy (G:Graph N d) (z:ℂ) (u:Fin N):ℝ:=∑x:G.val.neighborSet u,∑y:G.val.neighborSet u,
    if x=y then 0 else trunc (minor (G.val.adjMatrix ℂ) z u x.val y.val)
def markEnergy (G:Graph N d) (z:ℂ) (t:Coordinates G 1):ℝ:=
    ∑i:Fin d,∑k:Fin d,if i=k then 0 else trunc (observe (state G t).val z (0,i) (0,k))
theorem root_set (G:Graph N d) (t:Coordinates G 1):roots (m G t)={t.1 0}:=by
  ext x;constructor
  · rintro ⟨i,rfl⟩;rw [Subsingleton.elim i 0];rfl
  · intro h;exact ⟨0,h.symm⟩
theorem one (G:Graph N d) (t:Coordinates G 1) (z:ℂ) (i k:Fin d):
   observe (state G t).val z (0,i) (0,k)=
      minor (G.val.adjMatrix ℂ) z (t.1 0) (t.2.1 0 i).val (t.2.1 0 k).val:=by
  let u:=t.1 0
  let x:=(t.2.1 0 i).val
  let y:=(t.2.1 0 k).val
  have hx:x≠u:=(t.2.1 0 i).property.ne.symm
  have hy:y≠u:=(t.2.1 0 k).property.ne.symm
  have h₁:x∉({u}:Set (Fin N)):=hx
  have h₂:y∉({u}:Set (Fin N)):=hy
  change maskedDeletedGreen (G.val.adjMatrix ℂ) (roots (m G t)) z x y=minor _ z u x y
  rw [root_set G t]
  change maskedDeletedGreen _ ({u}:Set (Fin N)) z x y=_
  simp only [maskedDeletedGreen,dif_pos h₁,dif_pos h₂,minor,dif_pos hx,dif_pos hy,deletedMatrix]
  exact Vu.DefectActualNestedRootMinor.kernel_instance _ z _ _
theorem sum (G:Graph N d) (t:Coordinates G 1) (z:ℂ):markEnergy G z t=energy G z (t.1 0):=by
  let E:=t.2.1 0
  let f:=fun (x y:G.val.neighborSet (t.1 0))=>if x=y then (0:ℝ) else trunc (minor (G.val.adjMatrix ℂ) z (t.1 0) x.val y.val)
  change (∑i:Fin d,∑k:Fin d,if i=k then (0:ℝ) else _)=∑x,∑y,f x y
  calc
    _=(∑i:Fin d,∑k:Fin d,f (E i) (E k)):=by
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro k _
      simp only [f,E.injective.eq_iff,one G t]
      by_cases h:i=k
      · simp only [h,if_true]
      · simp only [h,if_false];rfl
    _=_:=by
      simp only [Equiv.sum_comp E]
      exact Equiv.sum_comp E (fun x=>∑y,f x y)
theorem mean (G:Graph N d) (hN:0<N) (hd:0<d) (z:ℂ):
    (𝔼 t:Coordinates G 1,markEnergy G z t)=𝔼 u:Fin N,energy G z u:=by
  let e:Coordinates G 1≃RootMark G:=(groupEquiv G 1).trans (Equiv.funUnique (Fin 1) (RootMark G))
  rw [Fintype.expect_equiv e _ (fun t:RootMark G=>energy G z t.1) (fun t=>sum G t z)]
  exact root_law G hN hd _
theorem aggregate (R:ℕ) (hN:0<N) (hd:0<d) (z:ℂ) (M:ℝ) (hM:0≤M)
    (hs:∀i k:Fin d,i≠k→
        (𝔼 G:Graph N d,𝔼 t:Coordinates G 1,if good R G then trunc (observe (state G t).val z (0,i) (0,k)) else 0)≤M):
    (𝔼 G:Graph N d,if good R G then (𝔼 u:Fin N,energy G z u) else 0)≤(d:ℝ)^2*M:=by
  let U:=fun (i k:Fin d) (G:Graph N d) (t:Coordinates G 1)=>if i=k then (0:ℝ) else if good R G then trunc (observe (state G t).val z (0,i) (0,k)) else 0
  have hsum(G:Graph N d):(if good R G then (𝔼 u:Fin N,energy G z u) else 0)=
      ∑i:Fin d,∑k:Fin d,𝔼 t:Coordinates G 1,U i k G t:=by
    simp only [←Finset.expect_sum_comm]
    by_cases h:good R G
    · rw [if_pos h,←mean G hN hd z]
      apply Finset.expect_congr rfl;intro t _;simp only [markEnergy,U,if_pos h]
    · simp only [if_neg h,U,ite_self,Finset.sum_const_zero,Finset.expect_const_zero]
  have per(i k:Fin d):(𝔼 G:Graph N d,𝔼 t:Coordinates G 1,U i k G t)≤M:=by
    by_cases he:i=k
    · simpa only [U,if_pos he,Finset.expect_const_zero] using hM
    · simpa only [U,if_neg he] using hs i k he
  simp_rw [hsum]
  simp only [Finset.expect_sum_comm]
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun k _=>per i k))
  exact H.trans_eq (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring)
#print axioms one
#print axioms sum
#print axioms mean
#print axioms aggregate
end Vu.DefectActualSingleRootEnergy
