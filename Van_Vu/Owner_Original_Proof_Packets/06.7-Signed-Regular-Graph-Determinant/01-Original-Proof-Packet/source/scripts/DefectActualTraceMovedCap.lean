import scripts.DefectActualRestrictedTraceTest
import scripts.DefectActualOrdinaryRejection
/-! The bounded inversion test is quantitatively small on each accepted
native ordinary switch. It is identically zero on all other proposals. -/
noncomputable section
open LocalLaw Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualTreeCavityNormalization
 Vu.DefectActualOldMarkedCavity Vu.DefectKestenMcKayCavityGlue Vu.DefectActualPairedEntryCap
 Vu.DefectActualHYMarkedDeletion Vu.DefectActualLiteralSourceCaps Vu.DefectActualSourceRescaling
 Vu.DefectActualOldOnlyWard Vu.DefectActualOrdinaryHYGeometry Vu.DefectActualOrdinaryRejection
 Vu.DefectActualMarkedStarGeometry Vu.DefectActualDeletedPairComparison Vu.DefectActualRestrictedTraceTest
 Vu.DefectMesoscopicInversionTest Vu.DefectMesoscopicQuadraticCenter Vu.DefectActualMeanBondPolynomial
namespace Vu.DefectActualTraceMovedCap
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
abbrev Block:=Matrix (I 2) (I 2) ℂ
local notation "a₀" => ((0,false):I 2)
local notation "b₀" => ((0,true):I 2)
local notation "c₀" => ((1,false):I 2)
local notation "e₀" => ((1,true):I 2)
def x (Q:Block):ℂ:=1-Q a₀ b₀-Q c₀ e₀+Q a₀ e₀+Q b₀ c₀
def y (Q:Block):ℂ:=Q a₀ a₀+Q c₀ c₀-2*Q a₀ c₀
def z (Q:Block):ℂ:=Q b₀ b₀+Q e₀ e₀-2*Q b₀ e₀
theorem four (w x y z:ℂ) (E:ℝ) (h₁:‖w‖≤E) (h₂:‖x‖≤E) (h₃:‖y‖≤E) (h₄:‖z‖≤E):‖w+x+y+z‖≤4*E:=by
  apply (norm_add_le ..).trans;apply (add_le_add_right (norm_add_le ..) _).trans
  apply (add_le_add_right (add_le_add_right (norm_add_le ..) _) _).trans;linarith
theorem coordinates (Q T:Block) (E:ℝ) (h:∀i j,‖Q i j-T i j‖≤E):
    ‖x Q-x T‖≤4*E ∧ ‖y Q-y T‖≤4*E ∧ ‖z Q-z T‖≤4*E:=by
  let f:=fun i j=>Q i j-T i j
  have hn(i j):‖-(f i j)‖≤E:=by rw [norm_neg];exact h _ _
  constructor
  · rw [show x Q-x T= -(f a₀ b₀)+ -(f c₀ e₀)+f a₀ e₀+f b₀ c₀ by unfold x f;ring];exact four _ _ _ _ E (hn ..) (hn ..) (h ..) (h ..)
  constructor
  · rw [show y Q-y T=f a₀ a₀+f c₀ c₀+ -(f a₀ c₀)+ -(f a₀ c₀) by unfold y f;ring];exact four _ _ _ _ E (h ..) (h ..) (hn ..) (hn ..)
  · rw [show z Q-z T=f b₀ b₀+f e₀ e₀+ -(f b₀ e₀)+ -(f b₀ e₀) by unfold z f;ring];exact four _ _ _ _ E (h ..) (h ..) (hn ..) (hn ..)
theorem tree (m h:ℂ) (hl:h*(1+m*h)=m):
    x (K₀ m h)=1-2*(-m*h) ∧ y (K₀ m h)=2*m ∧ z (K₀ m h)=2*m ∧
    detₛ (x (K₀ m h)) (y (K₀ m h)) (z (K₀ m h))=1:=by
  have hh:=center_zero m h hl
  simp [x,y,z,K₀,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,Matrix.one_apply,detₛ]
  repeat' constructor
  all_goals first | (solve | ring) | linear_combination -4*hh
theorem test_small (Q:Block) (m h:ℂ) (E:ℝ) (hE:0≤E) (hE1:E≤1) (hm:‖m‖≤1) (hh:‖h‖≤1) (hl:h*(1+m*h)=m)
    (hcap:∀i j,‖Q i j-K₀ m h i j‖≤E):‖test (detₛ (x Q) (y Q) (z Q))‖≤336*E:=by
  let T:Block:=K₀ m h
  have ho:=tree m h hl;have hc:=coordinates Q T E hcap
  have hp:‖-m*h‖≤1:=by rw [norm_mul,norm_neg];exact (mul_le_mul hm hh (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have ha:‖x T‖≤3:=by rw [show x T=1-2*(-m*h) from ho.1];apply (norm_sub_le ..).trans;rw [norm_one,norm_mul,Complex.norm_ofNat];linarith
  have hb:‖y T‖≤2:=by rw [show y T=2*m from ho.2.1,norm_mul,Complex.norm_ofNat];linarith
  have hd:‖z T‖≤2:=by rw [show z T=2*m from ho.2.2.1,norm_mul,Complex.norm_ofNat];linarith
  have hg (a b:ℂ)(h₁:‖a-b‖≤4*E)(h₂:‖b‖≤3):‖a‖≤7:=by have hw:=norm_add_le (a-b) b;rw [sub_add_cancel] at hw;linarith
  have hw:=diff (x Q) (y Q) (z Q) (x T) (y T) (z T) 7 (by norm_num) (hg _ _ hc.1 ha) (by linarith)
    (hg _ _ hc.2.1 (by linarith)) (by linarith)
  have ht:detₛ (x T) (y T) (z T)=1:=ho.2.2.2
  rw [ht,energy] at hw
  have hs:‖detₛ (x Q) (y Q) (z Q)-1‖≤168*E:=by
    nlinarith only [hw,pow_le_pow_left₀ (norm_nonneg _) hc.1 2,pow_le_pow_left₀ (norm_nonneg _) hc.2.1 2,pow_le_pow_left₀ (norm_nonneg _) hc.2.2 2,norm_nonneg (detₛ (x Q) (y Q) (z Q)-1),hE]
  have hy:=lipschitz (detₛ (x Q) (y Q) (z Q)) 1
  rw [Vu.DefectActualRestrictedTraceTest.one,sub_zero] at hy;linarith
theorem literal (s:Proposal N d) (hd:3≤d) (η a C:ℝ) (hη:0<η) (r l R:ℕ) (hr:r≤l) (hR:4*l+1≤R):
    let P:=fun G:Graph N d=>RealSourceLocalLawAt (by omega) a l C (param d η) (G:LocalLaw.RegularGraph N d)
    let E:=err d r η (error a C d N l (param d η))
    0≤E→E≤1→‖K (admiss R r P) η s‖≤336*E:=by
  intro P E hE hE1
  let G:=graphOf s;let q:=admiss R r P
  by_cases hh:guard q s
  · have hg:=hh.2.1.1;have hp:=hh.2.1.2.2
    have hz:0<(param d η).im:=by simpa [param,Complex.div_ofReal_im,Complex.mul_im] using div_pos hη (factor_pos d hd)
    have trees(i:I 2):(graphBall (graphOf s).val (v₂ s i) (r+1)).IsTree:=by
      apply tree_move _ _ _ _ (step s i)
      change (graphBall (graphOf s).val (if i.1=0 then Vu.DefectActualRegularSwitchLaw.a s else c s) (r+2)).IsTree
      rcases i with ⟨u,k⟩;fin_cases u
      · exact hp.1
      · exact hp.2.1
    let Q:Block:=fun i j=>raw G ((η:ℂ)*Complex.I) (v₂ s i) (v₂ s j)
    have hK:∀i j,‖Q i j-K₀ (center d η) (g d η) i j‖≤E:=actual_old G hd η hη (v₂ s) r l R hr hR hg trees (mates s) (different s r hp) _
      (fun i j=>literal_pairs _ hd a C l _ hz hh.2.1.2.1 _ _)
    have he:K q η s=test (detₛ (x Q) (y Q) (z Q)):=by
      rw [K,graphRatio_accepted_compression _ _ _ hη hh.1 hh.2,actual_switch_det_polynomial]
      rfl
    rw [he];exact test_small Q _ _ E hE hE1 (center_norm d η hd hη) (cavity_norm d η hd hη) (center_law d η hd hη) hK
  · rw [rejected s q η hη hh,norm_zero];positivity
#print axioms tree
#print axioms test_small
#print axioms literal
end Vu.DefectActualTraceMovedCap
