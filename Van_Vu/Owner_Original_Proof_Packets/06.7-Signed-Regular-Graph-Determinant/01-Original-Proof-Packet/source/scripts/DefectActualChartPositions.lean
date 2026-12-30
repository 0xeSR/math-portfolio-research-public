import scripts.DefectActualThreeCompletions
import scripts.DefectActualChartPhaseTransport
import scripts.DefectActualPhysicalCrossEnergy
/-! Transport the conjugate chart's guard, not a falsely common
three-chart guard, to the actual base iid oriented edges. The extra
old-edge orientation reversal only interchanges the two bits in the
second row block and leaves the graph/detector unchanged. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualDeletedPairComparison Vu.DefectActualThreeCompletions
 Vu.DefectActualChartPhaseTransport Vu.DefectActualOldOnlyWard
namespace Vu.DefectActualChartPositions
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
def reverseBit (b:Bool):Equiv.Perm (Fin 4):=if b then Equiv.swap 2 3 else Equiv.refl _
theorem vertex (b:Bool) (s:Proposal N d) (i:Fin 4):
  site (chart b s) i=site s (reverseBit b i):=by cases b <;> fin_cases i <;> rfl
theorem sameHalf (b:Bool) (i:Fin 4):decide (reverseBit b i<2)=decide (i<2):=by cases b <;> fin_cases i <;> rfl
theorem old_deleted (b:Bool) (s:Proposal N d):deleted (chart b s)=deleted s:=by
  cases b
  · rfl
  · exact orient_deleted s
theorem actual (b:Bool) (q:Proposal N d→Prop) (F:Graph N d→ℂ)
  (f:SimpleGraph (Fin N)→(Fin 4→Fin N)→ℂ):
  (𝔼 s:Proposal N d,(if active b q s then F (graphOf s)*f (deleted s) (fun i=>site s (idx b i)) else 0))=
    𝔼 s:Proposal N d,(if guard q s then F (graphOf s)*f (deleted s) (fun i=>site s (reverseBit b (idx b i))) else 0):=by
  let a:=fun s:Proposal N d=>if active b q s then F (graphOf s)*f (deleted s) (fun i=>site s (idx b i)) else 0
  have he:(𝔼 s:Proposal N d,a s)=𝔼 s:Proposal N d,a (chart b s):=(Fintype.expect_equiv (chartEquiv b) (fun s=>a (chart b s)) a (fun _=>rfl)).symm
  apply he.trans
  apply Finset.expect_congr rfl;intro s _
  have hg:active b q (chart b s)↔guard q s:=by rw [active,chart_inv b]
  by_cases hh:guard q s
  · simp only [a,if_pos hh,if_pos (hg.mpr hh),chart_graph,old_deleted,vertex]
  · simp only [a,if_neg hh,if_neg (fun h=>hh (hg.mp h))]
theorem symm (G:SimpleGraph (Fin N)) (η:ℝ) (x y:Fin N):deletedGreen η G x y=deletedGreen η G y x:=by
  let A:=G.adjMatrix ℂ-((η:ℂ)*Complex.I) • (1:Matrix (Fin N) (Fin N) ℂ)
  have h:A.transpose=A:=by
    ext i j
    simp only [A,Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply]
    simp [SimpleGraph.adjMatrix_apply,G.adj_comm,Matrix.one_apply,eq_comm]
  have hh:(A⁻¹).transpose=A⁻¹:=by rw [Matrix.transpose_nonsing_inv,h]
  exact (congrArg (fun A:Matrix (Fin N) (Fin N) ℂ=>A x y) hh).symm
def bit (i:Fin 4):Bool:=![false,true,false,true] i
def leftBit (i j:Fin 4):Bool:=if i<2 then bit i else bit j
def rightBit (i j:Fin 4):Bool:=if i<2 then bit j else bit i
theorem cross (s:Proposal N d) (η:ℝ) (i j:Fin 4) (h:decide (i<2)≠decide (j<2)):
  deletedGreen η (deleted s) (site s i) (site s j)=
     deletedGreen η (deleted s) (v₂ s (0,leftBit i j)) (v₂ s (1,rightBit i j)):=by
  fin_cases i <;> fin_cases j <;> first | (exfalso;exact h rfl) | rfl | exact symm _ _ _ _
#print axioms actual
#print axioms cross
end Vu.DefectActualChartPositions
