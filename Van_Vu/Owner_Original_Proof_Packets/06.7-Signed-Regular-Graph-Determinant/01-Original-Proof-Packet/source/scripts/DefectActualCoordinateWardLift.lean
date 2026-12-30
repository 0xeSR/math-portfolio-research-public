import scripts.DefectActualFixedRemoteMoment
import scripts.DefectActualStarSurgery
import scripts.DefectActualAnchorSeparation
/-! Lift the conditional physical Ward/Taylor moment to the exact star
mark law, by one explicit product chart. Root orders need not be
uniform independently of roots, but the remote oriented-edge draws
are product-uniform *before* all event restrictions. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarSurgery Vu.DefectActualRegularSwitchLaw Vu.DefectActualRemoteProfileMoment
  Vu.DefectActualFixedRemoteMoment Vu.DefectActualFixedRemoteJet Vu.DefectActualPairedEntryCap
namespace Vu.DefectActualCoordinateWardLift
variable {N d j n:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def RootOrder (G:Graph N d) (j:ℕ):=Σ p:Fin j→Fin N,(u:Fin j)→(Fin d≃G.val.neighborSet (p u))
noncomputable instance (G:Graph N d):Fintype (RootOrder G j):=by unfold RootOrder;infer_instance
def split (G:Graph N d) (E:Fin n≃Fin j×Fin d):Coordinates G j ≃ RootOrder G j×sample G n where
  toFun t:=(⟨t.1,t.2.1⟩,fun i=>t.2.2 (E i).1 (E i).2)
  invFun a:=⟨a.1.1,a.1.2,fun p k=>a.2 (E.symm (p,k))⟩
  left_inv t:=by
    rcases t with ⟨p,o,s⟩
    have eq:(fun u k=>s (E (E.symm (u,k))).1 (E (E.symm (u,k))).2)=s:=by funext u k;simp
    exact congrArg (fun s=> (⟨p,o,s⟩:Coordinates G j)) eq
  right_inv a:=by
    rcases a with ⟨⟨p,o⟩,s⟩
    have eq:(fun i=>s (E.symm ((E i).1,(E i).2)))=s:=by funext i;simp
    exact congrArg (fun s:sample G n=>((⟨p,o⟩,s):RootOrder G j×sample G n)) eq
def rootSet {G:Graph N d} (a:RootOrder G j):Set (Fin N):=Set.range a.1
theorem actual_law (G:Graph N d) (E:Fin n≃Fin j×Fin d) (F:RootOrder G j→sample G n→ℝ):
    (𝔼 t:Coordinates G j,F ((split G E t).1) ((split G E t).2))=𝔼 o:RootOrder G j,𝔼 e:sample G n,F o e:=by
  rw [Fintype.expect_equiv (split G E) _ (fun v=>F v.1 v.2) (fun _=>rfl)]
  exact Vu.DefectActualAnchorSeparation.prod_expect _
theorem actual (G:Graph N d) (hd:0<d) (hN:0<N) (E:Fin n≃Fin j×Fin d) (η:ℝ) (hη:0<η)
    (m h:ℂ) (εr ε:ℝ) (hm:m≠0) (hεr:0≤εr) (hh:‖h‖≤1) (ht:h*(1+m*h)=m)
    (hε:0≤ε) (sm:8*(Fintype.card (I n):ℝ)*ε≤1) (P:RootOrder G j→Prop)
    (B:RootOrder G j→sample G n→Prop) (i k:I n)
    (hr:∀o,P o→∀u v:rootSet o,‖green (G.val.adjMatrix ℂ) ((η:ℂ)*Complex.I) u.val v.val-(if u=v then m else 0)‖≤εr)
    (small:∀o,P o→(Fintype.card (rootSet o):ℝ)*(‖m⁻¹‖*εr)≤1/2):
    (𝔼 t:Coordinates G j,let w:=split G E t
      if P w.1 then fixedScore G (rootSet w.1) η m h ε (B w.1) i k w.2 else 0)≤
       coeff n*(Fintype.card (I n):ℝ)^2*ε^2*
         (𝔼 o:RootOrder G j,if P o then scale G (rootSet o) η m εr else 0):=by
  let A:=coeff n*(Fintype.card (I n):ℝ)^2*ε^2
  let F:=fun (o:RootOrder G j) (e:sample G n)=>if P o then fixedScore G (rootSet o) η m h ε (B o) i k e else 0
  rw [actual_law G E F,Finset.mul_expect]
  apply Finset.expect_le_expect;intro o _
  by_cases hp:P o
  · simp only [F,if_pos hp];exact Vu.DefectActualFixedRemoteMoment.actual G hd hN n (rootSet o) η hη m m h εr ε hm hεr (hr o hp) (small o hp) hh ht hε sm (B o) i k
  · simp [F,if_neg hp,Finset.expect]
#print axioms actual_law
#print axioms actual
end Vu.DefectActualCoordinateWardLift
