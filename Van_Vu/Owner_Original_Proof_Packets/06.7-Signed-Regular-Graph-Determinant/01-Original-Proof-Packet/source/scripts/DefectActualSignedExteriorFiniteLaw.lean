import scripts.DefectSignedExteriorTransform
import scripts.DefectActualSignedExteriorPhase
import GeneralizedBulk.Exterior.ConstructedJetDerivative
/-! Actual graph edge-pair law of the two fused exterior tags and every
finite exterior evaluation, identified with the tagged Gaussian law. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis GeneralizedBulk.Counting GeneralizedBulk.Gaussian GeneralizedBulk.External GeneralizedBulk.Exterior
open GeneralizedBulk.External.RegularSpectralData Vu.DefectActualSignedWindowField Vu.DefectActualSignedConstructedJets Vu.DefectSignedExteriorTransform Vu.DefectChargedPhase
open scoped Topology BigOperators Classical
namespace Vu.DefectActualSignedExteriorFiniteLaw
variable {S I V:Type*}[MeasurableSpace S][Countable I][Infinite I][Fintype V]
variable (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(p:Parameters)
def target(w:V→GraphNonreal)(j:V)(T:S→ℂ × ℂ)(z:S × (I→Fin 4→ℝ)):=
 (( (T z.1).2,(T z.1).1*unitPhase (constructedMatrix π X hX hm p z (w j)).det),
   finiteJetExterior (finiteValueJet (fun i=>(w i).val) (Z π X hX hm p z) (L π X hX hm p z)))
def source {n d:ℕ}(hn:0<n)(p:Parameters)(w:V→GraphNonreal)(j:V)(T:RegularGraph n d→ℂ × ℂ)(s:EdgePairState n d):=
 let G:RegularGraph n d:=⟨s.val.1,s.property.1⟩
 let u:=microscopicParameter n hn 0 p.scale p.scale_pos (w j)
 (((T G).2,(T G).1*unitPhase (graphBoundary G.val s.val.2 u.val).det),finiteValueEvaluation w (microscopicEdgePairExterior hn 0 p.scale 0 p.scale_pos s))
set_option maxHeartbeats 1900000
theorem actual {d:ℕ}(hd:3≤d)(N:ℕ→ℕ)(hn:∀n,0<N n)(hi:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) d)]
 (T:∀n,RegularGraph (N n) d→ℂ × ℂ)(K:ℝ)(hK:∀n x,‖T n x‖≤K)(r:ℕ→ℕ)(hr:StrictMono r)(leaf:Fin d)(w:V→GraphNonreal)(j:V)
 (π:Measure S)[IsProbabilityMeasure π](X:S→PresentedState I)(hX:Measurable X)(hm:Integrable (fun s=>‖(X s).scalar.val.2‖) π)(Jlim:S→ℂ × ℂ)(hJlim:Measurable Jlim)
 (hlinear:∀ᵐ s ∂π,anchoredLinearCoefficient (X s).scalar=0):
 let p:=p0 d hd
 let D:=canonicalSpectralData d N hn hi
 let P:=uniformEnsembleLaw d N
 let ρ:=π.map (fun s=>((X s).scalar,Jlim s))
 let J:=fun n ω=>T n (D.spectralRegularGraph n ω)
 WeakLawConverges (fun n=>P.map (fun ω=>(D.microscopicCountingState (r n) ω 0 p.scale 0,J (r n) ω))) ρ→
 WeakLawConverges (fun n=>(edgePairLaw (N (r n)) d).map (source (hn (r n)) p w j (T (r n))))
  ((π.prod (iidLaw (markLaw p.p) I)).map (target π X hX hm p w j Jlim)):=by
 intro p D P ρ J hbase
 let Q:=π.prod (iidLaw (markLaw p.p) I)
 let Pn:=fun n=>P.prod (uniformOrientedProposals (N (r n)) d)
 letI:∀n,IsProbabilityMeasure (uniformOrientedProposals (N (r n)) d):=fun n=>uniformOrientedProposals_isProbability _ _ (hn _) (by omega)
 letI:∀n,IsProbabilityMeasure (Pn n):=fun n=>inferInstance
 letI:IsProbabilityMeasure Q:=by dsimp [Q];infer_instance
 have hJ(n):Measurable (J n):=(measurable_of_finite (T n)).comp (D.measurable_spectralRegularGraph n)
 let SN:=fun n z=>finiteValueJet (fun i=>(w i).val) (D.rawCoordinateExtension (r n) 0 p.scale 0 z) (D.rawCoordinateDerivative (r n) 0 p.scale z)
 let Vt:=fun z=>finiteValueJet (fun i=>(w i).val) (Z π X hX hm p z) (L π X hX hm p z)
 let fN:=fun n (z:UniformEnsemble d N × ProposalSample (N (r n)) d)=>(J (r n) z.1,SN n z)
 let fT:=fun (z:S × (I→Fin 4→ℝ))=>(Jlim z.1,Vt z)
 have mN(n):Measurable (fN n):=((hJ _).comp measurable_fst).prodMk (measurable_finiteValueJet _ _ _ (D.measurable_rawCoordinateExtension (r n) 0 p.scale 0) (D.measurable_rawCoordinateDerivative (r n) 0 p.scale))
 have mT:Measurable fT:=(hJlim.comp measurable_fst).prodMk (measurable_finiteValueJet _ _ _ (mZ π X hX hm p) (mL π X hX hm p))
 let μ:=fun n=>(Pn n).map (fN n);let ξ:=Q.map fT
 letI:∀n,IsProbabilityMeasure (μ n):=fun n=>isProbabilityMeasure_map (mN n).aemeasurable
 letI:IsProbabilityMeasure ξ:=isProbabilityMeasure_map mT.aemeasurable
 have hw:WeakLawConverges μ ξ:=Vu.DefectActualSignedRawJets.actual hd N hn hi J hJ K (fun n ω=>hK n _) r hr leaf w π X hX hm Jlim hJlim hbase
 have hmT(z:S × (I→Fin 4→ℝ))(i:V):finiteRawJetMatrix (Vt z) i false=constructedMatrix π X hX hm p z (w i):=by ext a b;simp only [finiteRawJetMatrix,Vt,finiteValueJet,Bool.false_eq_true,↓reduceIte,Z,(w i).property,↓reduceDIte];rfl
 have hpred:MeasurableSet {z:(ℂ × ℂ) × FiniteRawJet V|∀i,IsUnit (finiteRawJetMatrix z.2 i false)}:=by
   have he:{z:(ℂ × ℂ) × FiniteRawJet V|∀i,IsUnit (finiteRawJetMatrix z.2 i false)}=⋂i,{z|(finiteRawJetMatrix z.2 i false).det≠0}:=by ext z;simp only [mem_setOf_eq,mem_iInter,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
   rw [he];exact MeasurableSet.iInter (fun i=>(isOpen_ne_fun ((continuous_finiteRawJetMatrix i false).matrix_det.comp continuous_snd) continuous_const).measurableSet)
 have hu:∀ᵐ y ∂ξ,∀i,IsUnit (finiteRawJetMatrix y.2 i false):=by
   apply (ae_map_iff mT.aemeasurable hpred).mpr
   filter_upwards [constructedMatrix_ae_isUnit π X hX hm p hlinear] with z hz
   intro i;change IsUnit (finiteRawJetMatrix (Vt z) i false);rw [hmT];exact hz (w i)
 have hh:=weak j μ ξ hw hu
 have heT:ξ.map (obs j)=Q.map (target π X hX hm p w j Jlim):=by
   rw [show ξ=Q.map fT by rfl,Measure.map_map (mobs j) mT];congr 1;funext z;unfold obs target;dsimp only [Function.comp_apply,fT];rw [hmT]
 have heN(n):(μ n).map (obs j)=(edgePairLaw (N (r n)) d).map (source (hn (r n)) p w j (T (r n))):=by
   rw [show μ n=(Pn n).map (fN n) by rfl,Measure.map_map (mobs j) (mN n)]
   refine Eq.trans ?_ (D.spectralPairSample_map_observable P (canonicalSpectralData_uniform d N hn hi) (r n) (by omega) (source (hn (r n)) p w j (T (r n))))
   congr 1;funext z
   have htag:J (r n) z.1=T (r n) ⟨(D.spectralPairSample (r n) z).val.1,(D.spectralPairSample (r n) z).property.1⟩:=rfl
   have hM:finiteRawJetMatrix (SN n z) j false=graphBoundary (D.simpleGraph (r n) z.1) (D.proposalEndpoints (r n) z.1 z.2) (microscopicParameter (N (r n)) (hn _) 0 p.scale p.scale_pos (w j)).val:=by
     ext a b
     change D.rawCoordinateExtension (r n) 0 p.scale 0 z (w j).val (Sum.inr (a,b))=_
     rw [D.rawCoordinateExtension_matrix _ _ _ _ _ _ p.scale_pos _ a b];simp only [graphBoundary,D.graphResolvent_simpleGraph];rfl
   have hExt:=D.finiteJetExterior_rawCoordinateExtension (r n) 0 p.scale 0 p.scale_pos w z
   refine Prod.ext (Prod.ext (by rfl) ?_) hExt
   change (J (r n) z.1).1*unitPhase (finiteRawJetMatrix (SN n z) j false).det=_
   rw [hM];rfl
 simpa only [heN,heT] using hh
#print axioms actual
end Vu.DefectActualSignedExteriorFiniteLaw
