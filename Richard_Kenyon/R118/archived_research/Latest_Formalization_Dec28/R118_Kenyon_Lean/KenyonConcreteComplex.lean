import KenyonComplexPairField
import KenyonSymmetricGaugeComplete
namespace KenyonConcreteComplex
open Lean.Grind SmartRealCompactness R118Elimination R118Degree R118Symmetric R118RootCount R118Complete R118Gauge KenyonComplexCounting KenyonFTASplit KenyonFTADirection KenyonUnitCircle KenyonSymmetricGaugeComplete KenyonRimFiber KenyonRimCoordinateEmbedding KenyonFullGaugeSpectrum KenyonPositivePhysicalGauge KenyonEdgeCoordinates KenyonEdgePhysical KenyonPhysicalChamber KenyonComplexEmbedding
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
abbrev CF (K:Type):=KenyonComplexPair.C K
theorem concrete_split_all (sup:SupExists (K:=K)):SplitAll (CF K):=
 split_all_from_complete sup KenyonComplexPair.coords
theorem concrete_symmetric_root_spectrum (sup:SupExists (K:=K))(m:Nat)(hm:2≤m):
 ∃rs:List (CF K),rs.Nodup∧rs.length=m-1∧(∀z,symG m z=0↔z∈rs)∧
 (∀z,z∈rs→KenyonComplexPair.sqNorm z=1)∧
 (open Classical in (rs.filter (fun z=>decide (IsRealImage (embed KenyonComplexPair.coords) z))).length=(if m%2=1 then 2 else 1))∧
 (open Classical in (rs.filter (fun z=>decide (¬IsRealImage (embed KenyonComplexPair.coords) z))).length=(if m%2=1 then m-3 else m-2)):=
 symmetric_complete_root_spectrum sup KenyonComplexPair.coords m hm
theorem concrete_symmetric_gauge_classification (sup:SupExists (K:=K))(m:Nat)(hm:2≤m):
 ∃rs:List (CF K),rs.Nodup∧rs.length=m-1∧(∀z,symG m z=0↔z∈rs)∧
 (∀z,z∈rs→KenyonComplexPair.sqNorm z=1)∧
 (∀W:FiniteTable m (CF K),OriginalSymTarget m W↔∃z,z∈rs∧W=finiteSymTable m z)∧
 (∀z w,z∈rs→w∈rs→(finiteSymTable m z=finiteSymTable m w↔z=w))∧
 (∀z,z∈rs→(IsRealTable (embed KenyonComplexPair.coords) (finiteSymTable m z)↔z=1∨(z= -1∧m%2=1)))∧
 (open Classical in (rs.filter (fun z=>decide (IsRealTable (embed KenyonComplexPair.coords) (finiteSymTable m z)))).length=(if m%2=1 then 2 else 1))∧
 (open Classical in (rs.filter (fun z=>decide (¬IsRealTable (embed KenyonComplexPair.coords) (finiteSymTable m z)))).length=(if m%2=1 then m-3 else m-2))∧
 (∀a b r c' a' b' r' c'':Nat→CF K,NonzeroRim a b r c' m→NonzeroRim a' b' r' c'' m→
   (GaugeEquivalent a b r c' a' b' r' c'' m↔∀i j,i<m→j<m→normalizedMatching a b r c' m i j=normalizedMatching a' b' r' c'' m i j)):=
 symmetric_complete_gauge_classification sup KenyonComplexPair.coords m hm
theorem concrete_physical_chamber (sup:SupExists (K:=K))(m s:Nat)(hm:2*s+2≤m):
 ∃E0:EdgeData K,VertexNormalized m E0∧EdgePositive m E0∧∃e:K,0<e∧
 ∀E:EdgeData K,VertexNormalized m E→EdgeClose m E0 E e→
 EdgePositive m E∧
 (∃w:Rim K,EdgeTarget m E w∧KenyonPositivePhysicalGauge.PositiveRim m w∧
    ∀w',EdgeTarget m E w'→KenyonPositivePhysicalGauge.PositiveRim m w'→SameGauge m w w')∧
 ∃xs:List (CF K),xs.Nodup∧xs.length=m-1∧
 (∀k,k∈xs→EdgeTarget m (embedEdges KenyonComplexPair.coords E) (rootRim KenyonComplexPair.coords m E k))∧
 (∀k l,k∈xs→l∈xs→(SameGauge m (rootRim KenyonComplexPair.coords m E k) (rootRim KenyonComplexPair.coords m E l)↔k=l))∧
 (∀w:Rim (CF K),EdgeTarget m (embedEdges KenyonComplexPair.coords E) w→∃k,k∈xs∧SameGauge m w (rootRim KenyonComplexPair.coords m E k))∧
 (open Classical in (xs.filter (fun k=>decide (RealRimGauge KenyonComplexPair.coords m (rootRim KenyonComplexPair.coords m E k)))).length=m-1-2*s)∧
 (open Classical in (xs.filter (fun k=>decide (¬RealRimGauge KenyonComplexPair.coords m (rootRim KenyonComplexPair.coords m E k)))).length=2*s)∧
 (∃k,k∈xs∧RealRimGauge KenyonComplexPair.coords m (rootRim KenyonComplexPair.coords m E k)∧
    ∀l,l∈xs→(edgePositiveClass KenyonComplexPair.coords m E l↔l=k)):=
 full_open_physical_chamber sup KenyonComplexPair.coords m s hm
end KenyonConcreteComplex
#print axioms KenyonConcreteComplex.concrete_split_all
#print axioms KenyonConcreteComplex.concrete_symmetric_gauge_classification
#print axioms KenyonConcreteComplex.concrete_physical_chamber

