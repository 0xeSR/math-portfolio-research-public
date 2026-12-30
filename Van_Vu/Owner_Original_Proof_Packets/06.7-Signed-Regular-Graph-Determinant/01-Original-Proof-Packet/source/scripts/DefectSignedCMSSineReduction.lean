import scripts.DefectSignedCMSNoBranch
import scripts.DefectSignedCMSAbsolute
/-! A bounded marked three-charge expectation on an arbitrary extension of
the actual anchored Sine-one law is zero as soon as the signed Ward identity
gives its deformed CMS system. The growth inputs of the analytic annihilator
are discharged by absolute integrals on the original unweighted Sine law. -/
noncomputable section
open BourgadeHuang BourgadeHuang.RationalBulk MeasureTheory Filter Set
open scoped Topology BigOperators Classical
namespace Vu.DefectSignedCMSSineReduction
open Vu.DefectSignedCMSNoBranch Vu.DefectSignedCMSAbsolute
abbrev law:Measure AnchoredCountingState:=sineBetaAnchoredLaw (1:ℚ) (by norm_num)
abbrev c:= charges 1 1 2
def b (Y:ℝ):Fin (1+2)→ℂ:=Fin.append (fun _ : Fin 1=>signAnchor true Y) (fun j:Fin 2=>signAnchor (eta j) Y)
theorem representative (Y:ℝ)(hY:0<Y)(i:Fin (1+2)):upperRepresentative (b Y i)=Complex.I*(Y:ℂ):=by
 refine Fin.addCases (fun j=>?_) (fun j=>?_) i
 · simp [b,signAnchor,CMS.signValue,upperRepresentative,abs_of_pos hY]
 · simp only [b,Fin.append_right]
   cases eta j <;> simp [signAnchor,CMS.signValue,upperRepresentative,abs_of_pos hY]
theorem domain (Y:ℝ)(hY:0<Y)(z:CMS.Point (1+2))(hz:z∈denominatorDomain 1 eta):ChargedDomain c (b Y) z:=by
 constructor
 · intro i
   have h:=congrArg Complex.im (representative Y hY i)
   simp only [upperRepresentative_im,Complex.mul_im,Complex.I_re,zero_mul,Complex.I_im,Complex.ofReal_re,one_mul,zero_add] at h
   exact abs_ne_zero.mp (h.trans_ne hY.ne')
 · intro i
   refine Fin.addCases (fun j=>?_) (fun j=>?_) i
   · intro hi;exact (hi (by simp [c,charges,realCharges])).elim
   · intro _
     have h:=hz j
     cases hh:eta j <;> simp only [hh,Bool.false_eq_true,↓reduceIte] at h
     · exact Or.inr ⟨h,by simp only [b,Fin.append_right,hh];simp [signAnchor,CMS.signValue,hY]⟩
     · exact Or.inl ⟨h,by simp only [b,Fin.append_right,hh];simp [signAnchor,CMS.signValue,hY]⟩
theorem vanish (Y:ℝ)(hY:0<Y)(F:CMS.Point (1+2)→ℂ)
 (ha:AnalyticOnNhd ℂ F (denominatorDomain 1 eta))
 (hP:∀z∈sectorialChamber (show (0:ℝ)<1 by norm_num) 1 eta,∀i,CMS.deformedOperator 1 c i F z=0)
 (hd:∀z,ChargedDomain c (b Y) z→‖F z‖≤absolute law c (b Y) z):
 EqOn F (fun _=>0) (denominatorDomain 1 eta):=by
 have hβ:(0:ℝ)<1:=by norm_num
 obtain ⟨a,ha',he⟩:=sineBetaAnchoredLaw_exponentialSquare (1:ℚ) (by norm_num)
 have hh:ExactHierarchy law 1:=by simpa using sineBetaAnchoredLaw_exactHierarchy (1:ℚ) (by norm_num)
 have hB:0<(Complex.I*(Y:ℂ)).im:=by simpa using hY
 have hn:((1:ℕ):ℝ)=((2:ℕ):ℝ)*1/2:=by norm_num
 apply no_branch F ha hP
 · have hz:=coefficientDirection_denominatorDomain (n:=1) hβ eta
   have hc:=abs_coefficient (n:=1) law 1 hβ hh ha' he eta (b Y) (coefficientDirection_offReal hβ eta) (domain Y hY _ hz) hn hB (representative Y hY)
   obtain ⟨C,hC,hcap⟩:=hc
   refine ⟨C,?_⟩
   filter_upwards [coefficientDirection_eventually_chamber (n:=1) hβ eta,eventually_gt_atTop (0:ℝ)] with r hch hr
   exact (hd _ (domain Y hY _ (largeChamber_subset_denominatorDomain _ eta hch))).trans (hcap r hr)
 · intro e
   have hn0:∑i,realCharges 1 1 2 i=0:=by rw [sum_realCharges,hn];ring
   have hbase:∀i:Fin (1+2),(realCharges 1 1 2 i:ℂ)≠ -1 →0<(reflectComplex (Fin.append e eta i) (b Y i)).im:=by
     intro i;refine Fin.addCases (fun j=>?_) (fun j=>?_) i
     · intro hx;exact (hx (by simp [realCharges])).elim
     · intro _;simpa [b] using (show 0<(reflectComplex (eta j) (signAnchor (eta j) Y)).im by simpa using hY)
   obtain ⟨C,hcap⟩:=abs_two_scale law 1 hh ha' he (realCharges 1 1 2) (b Y) (fun i=>(i.val:ℝ)) (Fin.append e eta) hn0 hB (representative Y hY) hbase
   refine ⟨C,?_⟩
   have hxi:StrictMono (fun i:Fin (1+2)=>(i.val:ℝ)):=by
     intro i j hij;dsimp;exact_mod_cast (show i.val<j.val from hij)
   filter_upwards [twoScaleRay_eventually_sectorialChamber hβ _ (fun _=>0) e eta 0 hxi,hcap] with r hch hr
   exact (hd _ (domain Y hY _ (largeChamber_subset_denominatorDomain _ eta hch))).trans hr
#print axioms vanish
end Vu.DefectSignedCMSSineReduction
