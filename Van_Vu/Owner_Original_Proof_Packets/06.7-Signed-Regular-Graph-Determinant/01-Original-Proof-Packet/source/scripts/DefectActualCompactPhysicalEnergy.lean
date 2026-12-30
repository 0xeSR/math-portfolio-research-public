import scripts.DefectActualCompactLinearTester
import scripts.DefectActualMesoscopicPhysicalEnergy
import scripts.DefectActualUnclippedOldBlock
import scripts.DefectActualTraceRemoveSpectralEvent
noncomputable section
open Matrix
open scoped BigOperators Classical
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualWeightedCross Vu.DefectActualConditionalSwitchDrift
open Vu.DefectActualMesoscopicCompression Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualCappedEdgeMoment Vu.DefectActualUnclippedOldBlock Vu.DefectActualPairedEntryCap
open Vu.DefectActualPairedCompletion Vu.DefectKestenMcKayCavityGlue Vu.DefectActualTraceRootCoercivity
open Vu.DefectActualMesoscopicPhysicalEnergy
namespace Vu.DefectActualCompactPhysicalEnergy
variable {N d:ℕ}
def m (d:ℕ) (η:ℝ):ℂ:=Vu.DefectActualTreeCavityNormalization.center d η
def o (d:ℕ) (η:ℝ):ℂ:= -(m d η*g d η)
def K (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η:ℝ):ℝ:=(𝔼 e:OrientedEdge G,‖p G η e-o d η‖^2)+(𝔼 e:OrientedEdge G,‖u G η e-m d η‖^2)+(𝔼 e:OrientedEdge G,‖v G η e-m d η‖^2)
def energyAt (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η:ℝ):ℝ:=𝔼 s:Pair G,energy (X G η s) (Y G η s) (Z G η s) (1-2*o d η) (2*m d η) (2*m d η)
theorem costs (G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η:ℝ)(e:OrientedEdge G):
 cost G η (0,false) (0,true) e=‖p G η e-o d η‖^2 ∧ cost G η (0,false) (0,false) e=‖u G η e-m d η‖^2 ∧ cost G η (0,true) (0,true) e=‖v G η e-m d η‖^2:=by
 simp [cost,old,Vu.DefectActualPairedCompletion.comp_apply,edgeSite,Matrix.sub_apply,Matrix.smul_apply,K₀,Matrix.one_apply,Vu.DefectActualPairedEntryCap.J,Vu.DefectActualPairedEntryCap.swap,p,u,v,m,o]
theorem refs(d:ℕ)(η:ℝ)(hd:3≤d)(hη:0<η):
 m d η=(Vu.DefectActualCompactReversalRoot.mu d η:ℂ)*Complex.I ∧ 1-2*o d η=(Vu.DefectActualCompactReversalRoot.bond d η:ℂ):=by
 have hm:=imaginary_center d η hd hη
 have ho:=Vu.DefectActualMeanBondInverse.tree_edge d η hη hd
 constructor
 · exact hm
 · unfold o m;rw [←neg_mul,ho,hm];unfold Vu.DefectActualCompactReversalRoot.bond Vu.DefectActualCompactReversalRoot.mu
   push_cast;ring_nf;simp only [Complex.I_sq];ring
theorem rprod {S T:Type*}[Fintype S][Fintype T](f:S×T→ℝ):(𝔼 s,f s)=𝔼 a,𝔼 b,f (a,b):=by
 simpa only [Finset.univ_product_univ] using Finset.expect_product (Finset.univ:Finset S) (Finset.univ:Finset T) f
theorem actual(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η h:ℝ)(hd:0<d)(hn:0<N)(hh:0<h)(hη:h≤η):
 energyAt G η≤48*(K G η+(1/h)^2/(N:ℝ)):=by
 letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];exact Nat.mul_pos hn hd)
 let J:ℝ:=(1/h)^2/(N:ℝ);let k:=K G η+J
 have hp:=hh.trans_le hη
 have hJ:0≤J:=by dsimp[J];positivity
 have h1(f:OrientedEdge G→ℂ):(0:ℝ)≤𝔼 e:OrientedEdge G,‖f e‖^2:=Finset.expect_nonneg (fun _ _=>sq_nonneg _)
 have hK:0≤K G η:=by unfold K;exact add_nonneg (add_nonneg (h1 _) (h1 _)) (h1 _)
 have hk1:(𝔼 e:OrientedEdge G,‖p G η e-o d η‖^2)≤k:=by dsimp [k,K];linarith only [h1 (fun e=>u G η e-m d η),h1 (fun e=>v G η e-m d η),hJ]
 have hk2:(𝔼 e:OrientedEdge G,‖u G η e-m d η‖^2)≤k:=by dsimp [k,K];linarith only [h1 (fun e=>p G η e-o d η),h1 (fun e=>v G η e-m d η),hJ]
 have hk3:(𝔼 e:OrientedEdge G,‖v G η e-m d η‖^2)≤k:=by dsimp [k,K];linarith only [h1 (fun e=>p G η e-o d η),h1 (fun e=>u G η e-m d η),hJ]
 let P:=fun e:OrientedEdge G=> -(p G η e-o d η);let U:=fun e:OrientedEdge G=>u G η e-m d η;let V:=fun e:OrientedEdge G=>v G η e-m d η
 have lr(f:OrientedEdge G→ℂ)(hw:(𝔼 e:OrientedEdge G,‖f e‖^2)≤k):
     (𝔼 s:Pair G,‖f s.1‖^2)≤k ∧ (𝔼 s:Pair G,‖f s.2‖^2)≤k:=by
   constructor <;> rw [rprod] <;> simpa only [Fintype.expect_const] using hw
 have H1:=lr P (by simpa only [P,norm_neg] using hk1);have H2:=lr U hk2;have H3:=lr V hk3
 let cross:=fun (i j:Bool)(s:Pair G)=>C G η i j s.1 s.2
 have HC(i j:Bool):(𝔼 s:Pair G,‖cross i j s‖^2)≤k:=by
   have hw:=Vu.DefectActualEdgeWard.actual_cross_ward G hd η hp i j
   rw [rprod];simp only [cross,C,Complex.sq_norm]
   apply hw.le.trans
   have hna:0<(N:ℝ):=Nat.cast_pos.mpr hn
   have hs:= (Complex.im_le_norm _).trans (Vu.DefectActualTraceRemoveSpectralEvent.signal_bound G η hn hp)
   have hh':1/η≤1/h:=one_div_le_one_div_of_le hh hη
   have hz:=mul_le_mul (hs.trans hh') hh' (one_div_nonneg.mpr hp.le) (one_div_nonneg.mpr hh.le)
   apply (show (Vu.DefectActualEdgeResolventMoments.signal G η).im/((N:ℝ)*η)≤J from ?_).trans (le_add_of_nonneg_left hK)
   change _≤(1/h)^2/(N:ℝ)
   calc _=((Vu.DefectActualEdgeResolventMoments.signal G η).im*(1/η))/(N:ℝ):=by ring
        _≤_:=div_le_div_of_nonneg_right (by simpa only [sq] using hz) hna.le
 have HN(i j:Bool):(𝔼 s:Pair G,‖-cross i j s‖^2)≤k:=by simpa only [norm_neg] using HC i j
 have Hx:=energy₄ (fun s:Pair G=>P s.1) (fun s=>P s.2) (cross false true) (cross true false) k H1.1 H1.2 (HC _ _) (HC _ _)
 have Hy:=energy₄ (fun s:Pair G=>U s.1) (fun s=>U s.2) (fun s=>-cross false false s) (fun s=>-cross false false s) k H2.1 H2.2 (HN _ _) (HN _ _)
 have Hz:=energy₄ (fun s:Pair G=>V s.1) (fun s=>V s.2) (fun s=>-cross true true s) (fun s=>-cross true true s) k H3.1 H3.2 (HN _ _) (HN _ _)
 have ex(s:Pair G):X G η s-(1-2*o d η)=P s.1+P s.2+cross false true s+cross true false s:=by dsimp [X,P,cross];ring
 have ey(s:Pair G):Y G η s-2*m d η=U s.1+U s.2+-cross false false s+-cross false false s:=by dsimp [Y,U,cross];ring
 have ez(s:Pair G):Z G η s-2*m d η=V s.1+V s.2+-cross true true s+-cross true true s:=by dsimp [Z,V,cross];ring
 simp only [energyAt,energy,ex,ey,ez,Finset.expect_add_distrib]
 change _≤48*k
 linarith only [Hx,Hy,Hz]
#print axioms actual
#print axioms costs
#print axioms refs
end Vu.DefectActualCompactPhysicalEnergy
