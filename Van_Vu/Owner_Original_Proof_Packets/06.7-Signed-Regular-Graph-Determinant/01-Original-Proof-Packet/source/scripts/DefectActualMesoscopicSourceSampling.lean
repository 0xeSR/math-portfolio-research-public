import scripts.DefectCanonicalSourceSpectrum
import scripts.DefectActualMesoscopicCompression
import GeneralizedBulk.Graph.ResolventMean
/-! The source's uniform neighbor-index proposal is the true pair of
independent oriented graph edges, not merely an identically-sized
sample. All four coordinates agree. -/
noncomputable section
open MeasureTheory
open scoped Classical BigOperators
open Vu.DefectActualRegularSwitchLaw Vu.DefectCanonicalSourceSpectrum
namespace Vu.DefectActualMesoscopicSourceSampling
open GeneralizedBulk.Graph.CanonicalSpectrum
variable {N d:ℕ}
abbrev Gph:=GeneralizedBulk.Graph.RegularGraph
def edge (G:Gph N d):Fin N×Fin d≃OrientedEdge (localGraph G) where
 toFun w:=⟨w.1,neighborEquiv G w.1 w.2⟩
 invFun w:=⟨w.1,(neighborEquiv G w.1).symm w.2⟩
 left_inv:=by rintro ⟨v,j⟩;simp
 right_inv:=by rintro ⟨v,j⟩;simp
def pair (G:Gph N d):((Fin N×Fin d)×(Fin N×Fin d))≃Vu.DefectActualMesoscopicCompression.Pair (localGraph G):=(edge G).prodCongr (edge G)
theorem endpoints(G:Gph N d)(w:(Fin N×Fin d)×(Fin N×Fin d)):
 let s:=pair G w; (s.1.1,s.1.2.val,s.2.1,s.2.2.val)=(w.1.1,graphNeighbor G w.1.1 w.1.2,w.2.1,graphNeighbor G w.2.1 w.2.2):=rfl
theorem expected(G:Gph N d)(hn:0<N)(hd:0<d)(F:Vu.DefectActualMesoscopicCompression.Pair (localGraph G)→ℂ):
 (∫w,F (pair G w) ∂GeneralizedBulk.Graph.uniformOrientedProposals N d)=𝔼 s,F s:=by
 letI:Nonempty (Fin N):=⟨⟨0,hn⟩⟩;letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
 unfold GeneralizedBulk.Graph.uniformOrientedProposals;rw [GeneralizedBulk.Graph.integral_finiteUniform_complex]
 calc
   _=𝔼 w,F (pair G w):=by unfold GeneralizedBulk.Graph.complexAverage;rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv];ring
   _=_:=Fintype.expect_equiv (pair G) _ _ (fun _=>rfl)
#print axioms endpoints
#print axioms expected
end Vu.DefectActualMesoscopicSourceSampling
