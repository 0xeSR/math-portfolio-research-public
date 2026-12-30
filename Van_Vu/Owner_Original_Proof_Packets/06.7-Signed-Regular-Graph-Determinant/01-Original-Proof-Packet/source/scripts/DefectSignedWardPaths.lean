import scripts.DefectSignedCompactSource
import scripts.DefectSignedWickSource
import scripts.DefectSignedCMSMarkedAnnihilator
/-! Pass from finite Ward sources to arbitrary path primitives and cancel the
two base torques at the physical three charges. -/
noncomputable section
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
open Vu.DefectSignedCompactSource Vu.DefectSignedWickSource Vu.DefectSignedCMSSineReduction Vu.DefectSignedCMSNoBranch
open scoped BigOperators Topology Classical
namespace Vu.DefectSignedWardPaths
variable {Ω:Type*}[MeasurableSpace Ω]
theorem dividedGrowth {w u:ℂ}(hw:w.im≠0)(hu:u.im≠0):AnchoredGrowth (fun s=>anchoredDividedDifference s w u) 1:=by
 by_cases h:w=u
 · subst u;simpa only [anchoredDividedDifference_self _ hw] using anchoredGrowth_derivative hw
 · simpa only [anchoredDividedDifference_eq_quotient _ hw hu h] using ((anchoredGrowth_nevanlinna hw).sub (anchoredGrowth_nevanlinna hu)).div_const (w-u)
theorem headGrowth {w a:ℂ}(hw:w.im≠0)(ha:a.im≠0):AnchoredGrowth (fun s=>head s a w) 2:=
 ((RationalBulk.anchoredGrowth_loopHead 1 hw).add ((dividedGrowth hw (show (star a).im≠0 by simpa using ha)).mono (by omega))).sub ((dividedGrowth hw ha).mono (by omega))
theorem paths (q:ℕ)(ν:Measure Ω)(X:Ω→AnchoredCountingState)(mX:Measurable X)(hL:ν.map X=Vu.DefectSignedCMSMarkedSeries.law)
 (M:Ω→ℂ)(hM:∀ᵐ x ∂ν,‖M x‖≤1)(H:AnchoredCountingState→ℂ)(hH:AnchoredGrowth H 2)(β:ℝ)(c u v:Fin (q+1)→ℂ)(huv:∀j,SameOpenHalfPlane (u j) (v j)){z:ℂ}(hz:z.im≠0)
 (finite:FiniteWard ν X M H β z):
 (∫ x,M x*((H (X x)+(2/(β:ℂ))*∑j,c j*(anchoredDividedDifference (X x) z (u j)-anchoredDividedDifference (X x) z (v j)))*Complex.exp (∑j,c j*nevanlinnaPathPrimitive (X x) (u j) (v j))) ∂ν)=0:=by
 let γ : Fin (q+1) × RatioInterval → ℂ := fun t => ratioPath (u t.1) (v t.1) t.2
 let ρ : Fin (q+1) × RatioInterval → ℂ := fun t => c t.1*(u t.1-v t.1)
 have hγ : Continuous γ := continuous_prod_of_discrete_left.mpr
   (fun j => (continuous_ratioPath (u j) (v j)).comp continuous_subtype_val)
 have hρ : Continuous ρ := by
   exact ((continuous_of_discreteTopology : Continuous c).comp continuous_fst).mul
     (((continuous_of_discreteTopology : Continuous u).comp continuous_fst).sub
       ((continuous_of_discreteTopology : Continuous v).comp continuous_fst))
 have hoff (t : Fin (q+1) × RatioInterval) : (γ t).im ≠ 0 :=
   ratioPath_offReal (huv t.1) t.2.property
 have hF (s : AnchoredCountingState) : Continuous (fun t => ρ t*anchoredNevanlinna s (γ t)) := by
   apply hρ.mul
   apply continuous_iff_continuousAt.mpr
   intro t
   exact (differentiableAt_anchoredNevanlinna s (hoff t)).continuousAt.comp hγ.continuousAt
 have hG (s : AnchoredCountingState) : Continuous
     (fun t => ρ t*((2/(β : ℂ))*anchoredInteraction s z (γ t))) := by
   apply hρ.mul (continuous_const.mul _)
   apply continuous_iff_continuousAt.mpr
   intro t
   exact (continuousAt_anchoredInteraction_right s hz (hoff t)).comp hγ.continuousAt
 have hprim (s : AnchoredCountingState) :
     (∫ t, ρ t*anchoredNevanlinna s (γ t) ∂ratioSourceMeasure (q+1)) =
       ∑ j, c j*nevanlinnaPathPrimitive s (u j) (v j) := by
   rw [integral_ratioSource _ (hF s)]
   apply Finset.sum_congr rfl
   intro j _
   simp only [ρ, γ, mul_assoc, nevanlinnaPathPrimitive, integral_const_mul]
 have hint (s : AnchoredCountingState) :
     (∫ t, ρ t*((2/(β : ℂ))*anchoredInteraction s z (γ t)) ∂ratioSourceMeasure (q+1)) =
       (2/(β : ℂ))*∑ j, c j*(anchoredDividedDifference s z (u j)-anchoredDividedDifference s z (v j)) := by
   rw [integral_ratioSource _ (hG s), Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j _
   have h := integral_ratioPath_interaction s (huv j) hz
   have hpos : (∫ t : RatioInterval, (u j-v j)*
       anchoredInteraction s z (ratioPath (u j) (v j) t) ∂ratioIntervalMeasure) =
         anchoredDividedDifference s z (u j)-anchoredDividedDifference s z (v j) := by
     calc
       _ = -(∫ t : RatioInterval, -(u j-v j)*
           anchoredInteraction s z (ratioPath (u j) (v j) t) ∂ratioIntervalMeasure) := by
         rw [← integral_neg]
         apply integral_congr_ae
         exact Filter.Eventually.of_forall (fun t => by ring)
       _ = _ := by rw [h, neg_sub]
   change (∫ t : RatioInterval, (c j*(u j-v j))*((2/(β : ℂ))*
     anchoredInteraction s z (ratioPath (u j) (v j) t)) ∂ratioIntervalMeasure) = _
   simp_rw [show ∀ a b d : ℂ, (c j*a)*(b*d) = b*(c j*(a*d)) by intros; ring]
   rw [integral_const_mul, integral_const_mul, hpos]
 have h:=compact (ratioSourceMeasure (q+1)) γ ρ hγ hρ hoff ν X mX hL M hM H hH β hz finite
 simpa only [hprim,hint] using h.2
theorem bases(Y:ℝ)(f:ℂ→ℂ):
 2*(∑j,c j*f (b Y j))=f (star ((Y:ℂ)*Complex.I))-f ((Y:ℂ)*Complex.I):=by
 have b0:b Y 0=(Y:ℂ)*Complex.I:=by rw [show (0:Fin (1+2))=Fin.castAdd 2 (0:Fin 1) by decide];simp only [b,Fin.append_left];simp [eta,signAnchor,CMS.signValue,Complex.star_def] <;> ring
 have b1:b Y 1=(Y:ℂ)*Complex.I:=by rw [show (1:Fin (1+2))=Fin.natAdd 1 (0:Fin 2) by decide];simp only [b,Fin.append_right];simp [eta,signAnchor,CMS.signValue,Complex.star_def] <;> ring
 have b2:b Y 2=star ((Y:ℂ)*Complex.I):=by rw [show (2:Fin (1+2))=Fin.natAdd 1 (1:Fin 2) by decide];simp only [b,Fin.append_right];simp [eta,signAnchor,CMS.signValue,Complex.star_def] <;> ring
 rw [show (∑j,c j*f (b Y j))=c 0*f (b Y 0)+c 1*f (b Y 1)+c 2*f (b Y 2) by rw [Fin.sum_univ_three],b0,b1,b2]
 have c0:c 0= -1:=by rw [show (0:Fin (1+2))=Fin.castAdd 2 (0:Fin 1) by decide];norm_num [c,charges,realCharges]
 have c1:c 1=1/2:=by rw [show (1:Fin (1+2))=Fin.natAdd 1 (0:Fin 2) by decide];norm_num [c,charges,realCharges]
 have c2:c 2=1/2:=by rw [show (2:Fin (1+2))=Fin.natAdd 1 (1:Fin 2) by decide];norm_num [c,charges,realCharges]
 rw [c0,c1,c2];ring
theorem ward (ν:Measure Ω)(X:Ω→AnchoredCountingState)(mX:Measurable X)(hL:ν.map X=Vu.DefectSignedCMSMarkedSeries.law)
 (B:Ω→ℂ)(mB:Measurable B)(hB:∀x,‖B x‖≤1)(Y:ℝ)(hY:0<Y)
 (finite:∀w:ℂ,w.im≠0→FiniteWard ν X B (fun s=>head s ((Y:ℂ)*Complex.I) w) 1 w):
 Vu.DefectSignedCMSMarkedAnnihilator.Ward ν X B 1 c (b Y):=by
 intro z hz i
 have hw: (z i).im≠0:=(hz i).left_offReal
 have ha:((Y:ℂ)*Complex.I).im≠0:=by simpa using hY.ne'
 have hh:=paths 2 ν X mX hL B (Eventually.of_forall hB) _ (headGrowth hw ha) 1 c z (b Y) hz hw (finite (z i) hw)
 obtain ⟨t,ht,he⟩:=sineBetaAnchoredLaw_exponentialSquare (1:ℚ) (by norm_num)
 have hExact:RationalBulk.ExactHierarchy Vu.DefectSignedCMSMarkedSeries.law (1:ℝ):=by simpa only [Rat.cast_one] using sineBetaAnchoredLaw_exactHierarchy (1:ℚ) (by norm_num)
 have hq:=RationalBulk.weightedRatioPrimitives_integrable_and_endpoint_loop Vu.DefectSignedCMSMarkedSeries.law 1 hExact ht he c z (b Y) hz hw
 have hObs(s):chargedObservable c (b Y) s z=Complex.exp (∑j,c j*nevanlinnaPathPrimitive s (z j) (b Y j)):=chargedObservable_eq_exp c (b Y) z hz s
 have hφ:Integrable (fun s=>chargedObservable c (b Y) s z) Vu.DefectSignedCMSMarkedSeries.law:=by simpa only [hObs] using hq.1
 rw [←hL] at hφ
 have hi:=hφ.comp_measurable mX
 constructor
 · apply hi.norm.mono' (mB.aestronglyMeasurable.mul hi.aestronglyMeasurable)
   exact Eventually.of_forall (fun x=>by change ‖B x*chargedObservable c (b Y) (X x) z‖≤‖chargedObservable c (b Y) (X x) z‖; rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hB x))
 · convert hh using 1
   apply integral_congr_ae;apply Eventually.of_forall;intro x
   have hbase:=bases Y (anchoredDividedDifference (X x) (z i))
   simp only [Complex.ofReal_one,div_one,mul_sub,Finset.sum_sub_distrib,hObs,head,Finset.mul_sum] at hbase ⊢
   linear_combination ((B x)*Complex.exp (∑j,c j*nevanlinnaPathPrimitive (X x) (z j) (b Y j)))*hbase
#print axioms paths
#print axioms ward
end Vu.DefectSignedWardPaths
