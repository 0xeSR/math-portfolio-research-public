import scripts.DefectActualCompactReversalRoot
import scripts.DefectActualMesoscopicCompression
noncomputable section
open scoped BigOperators Classical
open Vu.DefectActualCompactReversalRoot Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualMesoscopicRemovableTest Vu.DefectActualMesoscopicCompression
open Vu.DefectActualConditionalSwitchDrift Vu.DefectActualWeightedCross Vu.DefectActualRegularSwitchLaw
namespace Vu.DefectActualCompactLinearTester
def lin (a b c x y z:ℂ):ℂ:=2*a*(x-a)-c*(y-b)-b*(z-c)
theorem point(x y z a b c:ℂ)(M:ℝ)(hM:0≤M)(hx:‖x‖≤M)(ha:‖a‖≤M)(hy:‖y‖≤M)(hc:‖c‖≤M)(hu:detₛ a b c=1):
 ‖g (detₛ x y z)-lin a b c x y z‖≤(1+54*M^2)*energy x y z a b c:=by
 have h:=diff x y z a b c M hM hx ha hy hc;rw [hu] at h
 have herr:=Vu.DefectActualMesoscopicTestBranch.first_error (detₛ x y z)
 have e:detₛ x y z-1-lin a b c x y z=(x-a)^2-(y-b)*(z-c):=by rw [←hu];unfold detₛ lin;ring
 have he:‖detₛ x y z-1-lin a b c x y z‖≤energy x y z a b c:=by
   rw [e];apply (norm_sub_le ..).trans;rw [norm_pow,norm_mul];unfold energy
   nlinarith only [sq_nonneg (‖y-b‖-‖z-c‖),sq_nonneg ‖y-b‖,sq_nonneg ‖z-c‖]
 have h₀:‖g (detₛ x y z)-lin a b c x y z‖≤‖g (detₛ x y z)-(detₛ x y z-1)‖+‖detₛ x y z-1-lin a b c x y z‖:=norm_sub_le_norm_sub_add_norm_sub .. 
 exact h₀.trans (by linarith only [he,herr,h])
theorem avg {S:Type*}[Fintype S][Nonempty S] (a b c:ℂ)(x y z:S→ℂ):
 (𝔼 s:S,lin a b c (x s) (y s) (z s))=lin a b c (𝔼 s:S,x s) (𝔼 s:S,y s) (𝔼 s:S,z s):=by
 simp only [lin,Finset.expect_sub_distrib,←Finset.mul_expect,Fintype.expect_const]
theorem physical_mean {N d:ℕ} (G:Graph N d)(η:ℝ)(hn:0<N)(hd:3≤d)(hη:0<η):
 let a:ℂ:=bond d η;let m:ℂ:=(mu d η:ℂ)*Complex.I;let q:=R0 (N:=N) (d:=d) η
 (𝔼 s:Pair G,lin a (2*m) (2*m) (X G η s) (Y G η s) (Z G η s))=
 -Complex.I*(slope d η:ℂ)*(Vu.DefectActualEdgeResolventMoments.signal G η-m)+(4*a+8*m)*q:=by
 intro a m q;let w:=Vu.DefectActualEdgeResolventMoments.signal G η
 haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];exact Nat.mul_pos hn (by omega))
 have h:=means G η hn (by omega) hη
 rw [avg,h.1,h.2.1,h.2.2]
 have ha:1-2*(1+(η:ℂ)*Complex.I*m)/(d:ℂ)=a:=by
   change _=(bond d η:ℂ);unfold bond;push_cast;dsimp [m];ring_nf;simp only [Complex.I_sq];ring
 have hA:A N d η w-a= -2*(η:ℂ)*Complex.I/(d:ℂ)*(w-m)+2*q:=by unfold A;rw [←ha];dsimp [q];ring
 have hJ:J N d η w-2*m=2*(w-m)-2*q:=by unfold J;dsimp only [q];ring
 have hS:(slope d η:ℂ)=4*(η:ℂ)*a/(d:ℂ)+8*(mu d η:ℂ):=by unfold Vu.DefectActualCompactReversalRoot.slope;push_cast;rfl
 unfold lin;change 2*a*(A N d η w-a)-2*m*(J N d η w-2*m)-2*m*(J N d η w-2*m)=_
 rw [hA,hJ,hS];change _= -Complex.I*_*(w-m)+(4*a+8*m)*q
 dsimp only [m];ring
#print axioms point
#print axioms avg
#print axioms physical_mean
end Vu.DefectActualCompactLinearTester
