import scripts.DefectActualSignedStratumConvergence
import GeneralizedBulk.Gaussian.WindowStateLaw
import GeneralizedBulk.Gaussian.GlobalWindow
/-! The actual iid Gaussian extension of any marked base has the prescribed
finite window law on each count stratum, retaining the graph marks. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Gaussian
open GeneralizedBulk.Counting
open scoped Topology BigOperators ENNReal Classical
namespace Vu.DefectSignedMarkedWindowKernel
set_option maxHeartbeats 1400000
theorem fiber {S E F T V:Type*}[MeasurableSpace S][MeasurableSpace E][MeasurableSpace F][MeasurableSpace T][MeasurableSpace V]
 (P:Measure S)(Q:Measure E)[SFinite Q](R:Measure F)[SFinite R](A:Set S)(hA:MeasurableSet A)
 (f:S→T)(hf:Measurable f)(g:S × E→V)(hg:Measurable g)(k:S × F→V)(hk:Measurable k)
 (he:∀s∈A,Q.map (fun x=>g (s,x))=R.map (fun x=>k (s,x))):
 ((P.restrict A).prod Q).map (fun z=>(f z.1,g z))=((P.restrict A).prod R).map (fun z=>(f z.1,k z)):=by
 have h₁:Measurable (fun z:S × E=>(f z.1,g z)):=((hf.comp measurable_fst).prodMk hg)
 have h₂:Measurable (fun z:S × F=>(f z.1,k z)):=((hf.comp measurable_fst).prodMk hk)
 ext Z hZ
 rw [Measure.map_apply h₁ hZ,Measure.map_apply h₂ hZ,Measure.prod_apply (h₁ hZ),Measure.prod_apply (h₂ hZ)]
 apply lintegral_congr_ae
 filter_upwards [ae_restrict_mem hA] with s hs
 let D: Set V:=(fun y=>(f s,y)) ⁻¹' Z
 have hD:MeasurableSet D:=(measurable_const.prodMk measurable_id) hZ
 have eq:=congrArg (fun μ:Measure V=>μ D) (he s hs)
 have hg1:Measurable (fun x:E=>g (s,x)):=hg.comp (measurable_const.prodMk measurable_id)
 have hk1:Measurable (fun x:F=>k (s,x)):=hk.comp (measurable_const.prodMk measurable_id)
 change (Q.map (fun x=>g (s,x))) D=(R.map (fun x=>k (s,x))) D at eq
 rw [Measure.map_apply hg1 hD,Measure.map_apply hk1 hD] at eq
 exact eq
variable {S I V:Type*}[MeasurableSpace S][Countable I][Fintype V]
def field (X:S→PresentedState I)(p:Parameters)(R:ℝ)(w:V→ℂ × Bool)
 (z:S × (I→Fin 4→ℝ)):V→EndpointMatrix:=fun v=>globalWindowField X p R (w v) z
def poly {m:ℕ}(p:Parameters)(w:V→ℂ × Bool)(z:Vu.DefectActualSignedStratumConvergence.C.O m):Vu.DefectActualSignedStratumConvergence.C.B × (V→EndpointMatrix):=
 ((z.1.1.1,z.1.2),finiteParticleFamily p z.1.1.2.2 w z.2)
theorem cpoly {m:ℕ}(p:Parameters)(w:V→ℂ × Bool):Continuous (poly (m:=m) p w):=by
 let project:Vu.DefectActualSignedStratumConvergence.C.O m→WindowData m × ((Fin m × Fin 4)→ℝ):=fun z=>(z.1.1,z.2)
 have hproj:Continuous project:=(continuous_fst.comp continuous_fst).prodMk continuous_snd
 have hA:Continuous (fun z:Vu.DefectActualSignedStratumConvergence.C.O m=>z.1.1.1):=continuous_fst.comp (continuous_fst.comp continuous_fst)
 have hJ:Continuous (fun z:Vu.DefectActualSignedStratumConvergence.C.O m=>z.1.2):=continuous_snd.comp continuous_fst
 have hP:Continuous (fun z:Vu.DefectActualSignedStratumConvergence.C.O m=>finiteParticleFamily p z.1.1.2.2 w z.2):=
   continuous_snd.comp ((continuous_windowPolynomialState p w).comp hproj)
 exact (hA.prodMk hJ).prodMk hP
theorem target (P:Measure S)[IsProbabilityMeasure P](X:S→PresentedState I)(hX:Measurable X)
 (J:S→ℂ × ℂ)(hJ:Measurable J)(p:Parameters)(R:ℝ)(w:V→ℂ × Bool)(m:ℕ):
 let B:=fun x:S=>((X x).scalar,J x)
 let Q:=iidLaw (markLaw p.p) I
 let A:Set (Vu.DefectActualSignedStratumConvergence.C.WinBase m):={x|x.1.2.1=m}
 ((P.prod Q).map (fun z=>(B z.1,field X p R w z))).restrict {x|intervalCount x.1.1.val.1 (-R) R=m}=
   ((((P.map B).map (Vu.DefectActualSignedStratumConvergence.win m R)).restrict A).prod (finiteMarkLaw p.p m)).map (poly p w):=by
 intro B Q A
 have hB:Measurable B:=(PresentedState.measurable_scalar.comp hX).prodMk hJ
 let f:=fun x:S=>Vu.DefectActualSignedStratumConvergence.win m R (B x)
 have hf:Measurable f:=(Vu.DefectActualSignedStratumConvergence.mwin m R).comp hB
 have hA:MeasurableSet A:=(measurable_fst.comp (measurable_snd.comp measurable_fst)) (measurableSet_singleton m)
 let Z:Set S:=f ⁻¹' A
 have hZ:MeasurableSet Z:=hf hA
 let D:Set (Vu.DefectActualSignedStratumConvergence.C.B × (V→EndpointMatrix)):={x|intervalCount x.1.1.val.1 (-R) R=m}
 have hD:MeasurableSet D:=(((((measurable_intervalCount (-R) R).comp (measurable_fst.comp measurable_subtype_coe)).comp measurable_fst).comp measurable_fst)) (measurableSet_singleton m)
 have hg:Measurable (field X p R w):=measurable_pi_lambda _ (fun v=>measurable_globalWindowField X hX p R (w v))
 let k:=fun z:S × ((Fin m × Fin 4)→ℝ)=> (poly p w (f z.1,z.2)).2
 have hk:Measurable k:=(measurable_snd.comp (cpoly p w).measurable).comp ((hf.comp measurable_fst).prodMk measurable_snd)
 have hker(s:S)(hs:s∈Z): Q.map (fun y=>field X p R w (s,y))=(finiteMarkLaw p.p m).map (fun y=>k (s,y)):=by
   have hfun:(fun y=>field X p R w (s,y))=windowFamily p (X s).presentation (-R) R w:=by
     funext y v;exact globalWindowField_eq_windowField X p R (w v) (s,y)
   rw [hfun,windowFamily_law]
   change intervalCount (X s).scalar.val.1 (-R) R=m at hs
   cases hs
   rfl
 have h:=fiber P Q (finiteMarkLaw p.p m) Z hZ B hB (field X p R w) hg k hk hker
 have hbg:Measurable (fun z:S × (I→Fin 4→ℝ)=>(B z.1,field X p R w z)):=(hB.comp measurable_fst).prodMk hg
 change ((P.prod Q).map (fun z=>(B z.1,field X p R w z))).restrict D=_
 rw [Measure.restrict_map hbg hD]
 change Measure.map _ ((P.prod Q).restrict (Prod.fst ⁻¹' Z))=_
 have hprod:(P.prod Q).restrict (Prod.fst ⁻¹' Z)=(P.restrict Z).prod Q:=by
   have he:(Prod.fst ⁻¹' Z:Set (S × (I→Fin 4→ℝ)))=Z ×ˢ univ:=by ext s;simp
   rw [he,Measure.restrict_prod_eq_prod_univ]
 rw [hprod,h]
 rw [Measure.map_map (Vu.DefectActualSignedStratumConvergence.mwin m R) hB]
 change Measure.map _ ((P.restrict Z).prod (finiteMarkLaw p.p m))=Measure.map (poly p w) (((P.map f).restrict A).prod (finiteMarkLaw p.p m))
 rw [Measure.restrict_map hf hA]
 have hpush:=Measure.map_prod_map (P.restrict Z) (finiteMarkLaw p.p m) hf measurable_id
 rw [Measure.map_id] at hpush
 rw [hpush,Measure.map_map (cpoly p w).measurable (hf.prodMap measurable_id)];rfl
#print axioms target
end Vu.DefectSignedMarkedWindowKernel
