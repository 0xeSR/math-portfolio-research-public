import scripts.DefectActualMesoscopicQuadraticBias
/-! Actual independently sampled physical graph edges. The real-linear
term disappears *exactly*, leaving no fourth-moment or sample-cutoff input. -/
noncomputable section
open scoped BigOperators Classical ComplexConjugate
open Vu.DefectActualMesoscopicQuadraticBias Vu.DefectActualMesoscopicRemovableTaylor
open Vu.DefectActualMesoscopicRemovableTest Vu.DefectMesoscopicGlobalTaylor Vu.DefectMesoscopicInversionTest
open Vu.DefectMesoscopicQuadraticCenter Vu.DefectActualMesoscopicCompression
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicConditionalBias
variable {S:Type*}[Fintype S]
theorem star_avg(h:S→ℂ):(𝔼 s:S,star (h s))=star (𝔼 s:S,h s):=by
 simp only [Fintype.expect_eq_sum_div_card,star_div₀,star_sum,star_natCast]
theorem lin_avg(q:ℂ)(h:S→ℂ)(hh:(𝔼 s:S,h s)=0):(𝔼 s:S,lin q (h s))=0:=by
 unfold lin Vu.DefectMesoscopicGlobalTaylor.inner
 simp only [←Finset.expect_div,Finset.expect_sub_distrib,Finset.expect_add_distrib,←Finset.mul_expect,star_avg,hh,star_zero,mul_zero,add_zero,sub_zero,zero_div]
theorem tangent_avg(q:ℂ)(h:S→ℂ)(hh:(𝔼 s:S,h s)=0):(𝔼 s:S,tangent q (h s))=0:=by
 have hr:(𝔼 s:S,((h s).re:ℂ))=0:=by
   simp_rw [Complex.re_eq_add_conj];change (𝔼 s:S,(h s+star (h s))/2)=0
   simp only [←Finset.expect_div,Finset.expect_add_distrib,star_avg,hh,star_zero,add_zero,zero_div]
 unfold tangent;push_cast
 simp only [Finset.expect_sub_distrib,←Finset.mul_expect,←Finset.expect_mul,hr,hh,mul_zero,zero_mul,sub_zero]
variable [Nonempty S]
theorem actual_mean(x y z:S→ℂ)(a b c:ℂ)(M:ℝ)(hM:0≤M)(ha:‖a‖≤M)(hb:‖b‖≤M)(hc:‖c‖≤M)
 (hx:(𝔼 s:S,x s)=a)(hy:(𝔼 s:S,y s)=b)(hz:(𝔼 s:S,z s)=c):
 ‖(𝔼 s:S,g (detₛ (x s) (y s) (z s)))-g (detₛ a b c)‖≤(6+180*M^2)*(𝔼 s:S,energy (x s) (y s) (z s) a b c):=by
 let q:=detₛ a b c;let L:=fun s=>linear a b c (x s) (y s) (z s)
 have hL:(𝔼 s:S,L s)=0:=by
   simp only [L,linear,Finset.expect_sub_distrib,←Finset.mul_expect,hx,hy,hz,Fintype.expect_const,sub_self,mul_zero]
 have hl:=lin_avg q L hL
 have ht:=tangent_avg (test q) (fun s=>lin q (L s)) hl
 have hrew:(𝔼 s:S,g (detₛ (x s) (y s) (z s)))-g q=
   (𝔼 s:S,(g (detₛ (x s) (y s) (z s))-g q-tangent (test q) (lin q (L s)))):=by
   simp only [Finset.expect_sub_distrib,Fintype.expect_const,ht,sub_zero]
 rw [Finset.mul_expect];change ‖_-g q‖≤_;rw [hrew]
 apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro s _
 exact actual_point a b c (x s) (y s) (z s) M hM ha hb hc
theorem graph {N d:ℕ}(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η M:ℝ)(hN:0<N)(hd:0<d)(hη:0<η)(hM:0≤M)
 (hA:‖A N d η (signal G η)‖≤M)(hJ:‖J N d η (signal G η)‖≤M):
 ‖(𝔼 s:Pair G,g (detₛ (X G η s) (Y G η s) (Z G η s)))-g (D N d η (signal G η))‖≤
 (6+180*M^2)*(𝔼 s:Pair G,energy (X G η s) (Y G η s) (Z G η s) (A N d η (signal G η)) (J N d η (signal G η)) (J N d η (signal G η))):=by
 haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
 have h:=means G η hN hd hη
 exact actual_mean _ _ _ _ _ _ M hM hA hJ hJ h.1 h.2.1 h.2.2
#print axioms actual_mean
#print axioms graph
end Vu.DefectActualMesoscopicConditionalBias
