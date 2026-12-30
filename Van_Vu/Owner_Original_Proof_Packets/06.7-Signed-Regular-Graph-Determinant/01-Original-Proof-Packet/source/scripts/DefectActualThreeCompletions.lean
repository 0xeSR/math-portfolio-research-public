import scripts.DefectActualDeletedPairComparison
/-! Every pair of off-diagonal deleted-terminal entries can be put in
the iid old cross block simultaneously using at most one of the two
alternate completions. The second is the first literally conjugated
by reversing the orientation of the second old edge, which never
changes the underlying regular graph. No three-chart global guard is
needed: each covariance term may choose its own reversible chart. -/
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualDeletedPairComparison
namespace Vu.DefectActualThreeCompletions
variable {N d:ℕ}
def orient (s:Proposal N d):Proposal N d:=⟨⟨graphOf s,((a s,b s),(e s,c s))⟩,⟨s.property.1,s.property.2.symm⟩⟩
theorem orient_inv:Function.Involutive (@orient N d):=fun s=>by apply Subtype.ext;rfl
def rp (N d:ℕ):Equiv.Perm (Proposal N d):=(orient_inv (N:=N) (d:=d)).toPerm _
theorem orient_deleted (s:Proposal N d):deleted (orient s)=deleted s:=by
  change (graphOf s).val \ LocalLaw.switchingRemoved (a s) (b s) (e s) (c s)=_
  unfold deleted LocalLaw.switchingRemoved;rw [SimpleGraph.edge_comm (e s) (c s)]
def chart (b:Bool) (s:Proposal N d):Proposal N d:=if b then orient s else s
theorem chart_inv (b:Bool):Function.Involutive (@chart N d b):=by
  cases b
  · exact fun _=>rfl
  · exact orient_inv
def chartEquiv (b:Bool):Equiv.Perm (Proposal N d):=(chart_inv b).toPerm _
def τ (b:Bool):Equiv.Perm (Proposal N d):=(chartEquiv b).trans (((rawFlip_involutive N d).toPerm _).trans (chartEquiv b))
def active (b:Bool) (q:Proposal N d→Prop) (s:Proposal N d):Prop:=guard q (chart b s)
theorem transform (b:Bool) (s:Proposal N d):τ b s=chart b (rawFlip (chart b s)):=rfl
theorem usable (b:Bool) (q:Proposal N d→Prop) (s:Proposal N d):active b q (τ b s)↔active b q s:=by
  rw [active,transform,chart_inv b];exact guard_inv q _
theorem fixed_deleted (b:Bool) (q:Proposal N d→Prop) (s:Proposal N d) (h:active b q s):deleted (τ b s)=deleted s:=by
  have hc(t:Proposal N d):deleted (chart b t)=deleted t:=by cases b <;> first | rfl | exact orient_deleted _
  rw [transform,hc,rawFlip,dif_pos h.1,deleted_same,hc]
def site (s:Proposal N d) (i:Fin 4):Fin N:=![a s,b s,c s,e s] i
def idx (b:Bool) :Equiv.Perm (Fin 4):=Equiv.swap 1 (if b then 2 else 3)
theorem position (b:Bool) (q:Proposal N d→Prop) (s:Proposal N d) (h:active b q s) (i:Fin 4):
    site (τ b s) i=site s (idx b i):=by
  have hh:=h.1
  rw [transform,rawFlip,dif_pos hh]
  cases b <;> fin_cases i <;> rfl
/-- Cases are only the 36 possible pairs of offdiagonal supports; no
native code, sampling or oracle is used for this finite incidence fact. -/
theorem choose_chart:∀i j k l:Fin 4,i≠j→k≠l→∃m:Fin 3,
   let π:=if m=0 then Equiv.refl (Fin 4) else idx (m=2)
   (decide (π i<2)≠decide (π j<2)) ∧ (decide (π k<2)≠decide (π l<2)):=by
  decide
theorem weighted (b:Bool) (q:Proposal N d→Prop) (F:Proposal N d→ℂ) (f:SimpleGraph (Fin N)→(Fin 4→Fin N)→ℂ):
    (𝔼 s:Proposal N d,(if active b q s then F s*f (deleted s) (site s) else 0))=
      𝔼 s:Proposal N d,(if active b q s then F (τ b s)*f (deleted s) (fun i=>site s (idx b i)) else 0):=by
  let a:=fun s:Proposal N d=>if active b q s then F s*f (deleted s) (site s) else 0
  have he:(𝔼 s:Proposal N d,a s)=(𝔼 s:Proposal N d,a (τ b s)):=(Fintype.expect_equiv (τ b) (fun s=>a (τ b s)) a (fun _=>rfl)).symm
  apply he.trans;apply Finset.expect_congr rfl;intro s _
  by_cases h:active b q s
  · have hw:(site (τ b s))=(fun i=>site s (idx b i)):=funext (position b q s h)
    simp only [a,if_pos h,if_pos ((usable b q s).2 h),fixed_deleted b q s h,hw]
  · simp only [a,if_neg h,if_neg (fun hx=>h ((usable b q s).1 hx))]
#print axioms choose_chart
#print axioms weighted
end Vu.DefectActualThreeCompletions
