import GeneralizedBulk.Graph.ResolventJetsSubsequence
/-! Finite difference transfer preserving a pair of arbitrary ancillary tags,
without taking derivatives of (or imposing independence on) either tag. -/
noncomputable section
open MeasureTheory Filter Set BourgadeHuang GeneralizedBulk GeneralizedBulk.Graph
open GeneralizedBulk.Analysis GeneralizedBulk.External GeneralizedBulk.Exterior
open scoped Topology Classical BigOperators
namespace Vu.DefectSignedMarkedJetTransfer
set_option maxHeartbeats 1100000
variable {I J:Type*}[Fintype I][Fintype J]
theorem transfer {S:ℕ→Type*}{T:Type*}[∀n,MeasurableSpace (S n)][MeasurableSpace T]
 (P:∀n,Measure (S n))[∀n,IsProbabilityMeasure (P n)](Q:Measure T)[IsProbabilityMeasure Q]
 (w:I→ℂ)(ZN LN:∀n,S n→ℂ→J→ℂ)(Z L:T→ℂ→J→ℂ)(J₁:∀n,S n→ℂ × ℂ)(J₂:T→ℂ × ℂ)
 (h₁:∀n,Measurable (J₁ n))(h₂:Measurable J₂)(hZN:∀n u,Measurable (fun z=>ZN n z u))(hLN:∀n u,Measurable (fun z=>LN n z u))
 (hZ:∀u,Measurable (fun z=>Z z u))(hL:∀u,Measurable (fun z=>L z u))
 (hvalues:∀R:ℕ,WeakLawConverges (fun n=>(P n).map (fun z=>(J₁ n z,finitePairedValues w (1/((R:ℝ)+1)) (ZN n z))))
     (Q.map (fun z=>(J₂ z,finitePairedValues w (1/((R:ℝ)+1)) (Z z)))))
 (M:∀n,S n→ℝ)(K:ℝ)(hK:0≤K)(htight:∀δ:ℝ,0<δ→∃B:ℝ,0<B ∧∀n,(P n).real {z|B<M n z}≤δ)
 (hbound:∀(R n:ℕ) z,dist (finiteValueJet w (ZN n z) (LN n z)) (finiteDifferenceJet w (1/((R:ℝ)+1)) (ZN n z))≤(K/((R:ℝ)+1))*M n z)
 (hderiv:∀ᵐ z ∂Q,∀i j,HasDerivAt (fun u=>Z z u j) (L z (w i) j) (w i)):
 WeakLawConverges (fun n=>(P n).map (fun z=>(J₁ n z,finiteValueJet w (ZN n z) (LN n z)))) (Q.map (fun z=>(J₂ z,finiteValueJet w (Z z) (L z)))):=by
 let f:=fun R:ℕ=>Prod.map (id:ℂ × ℂ→ℂ × ℂ) (finiteDifferenceTransform (I:=I) (J:=J) (1/((R:ℝ)+1)))
 have hf(R):Continuous (f R):=continuous_id.prodMap (continuous_finiteDifferenceTransform _)
 have hmN(R n):Measurable (fun z=>(J₁ n z,finitePairedValues w (1/((R:ℝ)+1)) (ZN n z))):=(h₁ n).prodMk (measurable_finitePairedValues _ _ _ (hZN n))
 have hmT(R):Measurable (fun z=>(J₂ z,finitePairedValues w (1/((R:ℝ)+1)) (Z z))):=h₂.prodMk (measurable_finitePairedValues _ _ _ hZ)
 apply weakLaw_of_tight_dominated_approximations P Q (fun n z=>(J₁ n z,finiteValueJet w (ZN n z) (LN n z)))
   (fun R n z=>(J₁ n z,finiteDifferenceJet w (1/((R:ℝ)+1)) (ZN n z))) (fun R z=>(J₂ z,finiteDifferenceJet w (1/((R:ℝ)+1)) (Z z)))
   (fun z=>(J₂ z,finiteValueJet w (Z z) (L z))) (fun n=>(h₁ n).prodMk (measurable_finiteValueJet w _ _ (hZN n) (hLN n)))
   (fun R n=>(hf R).measurable.comp (hmN R n)) (fun R=>(hf R).measurable.comp (hmT R)) (h₂.prodMk (measurable_finiteValueJet w _ _ hZ hL))
   (fun R=>?_) M (fun R=>K/((R:ℝ)+1)) (fun R=>by positivity)
   (by simpa only [div_eq_mul_inv,mul_zero,one_mul] using (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat:Tendsto (fun R:ℕ=>K*(1/((R:ℝ)+1))) atTop (𝓝 (K*0))))
   htight (fun R n z=>by simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)] using hbound R n z)
   (hderiv.mono (fun z hz=>tendsto_const_nhds.prodMk_nhds (finiteDifferenceJet_tendsto_of_hasDerivAt w _ _ hz)))
 have hw:=weakLaw_map _ _ (hvalues R) (f R) (hf R)
 simpa only [Measure.map_map (hf R).measurable (hmN R _),Measure.map_map (hf R).measurable (hmT R)] using hw
#print axioms transfer
end Vu.DefectSignedMarkedJetTransfer
