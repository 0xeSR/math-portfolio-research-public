import scripts.DefectActualMesoscopicQuotientTaylor
import scripts.DefectActualMesoscopicConditionalBias
/-! Centered second-order bounds for BOTH inverse-free factors under the actual
marked edge law. The raw ratios need only second moments, not fourth. -/
noncomputable section
open scoped ComplexConjugate Classical BigOperators
open Vu.DefectMesoscopicInversionTest Vu.DefectActualMesoscopicRemovableTest Vu.DefectMesoscopicGlobalTaylor
open Vu.DefectActualMesoscopicQuotientFactors Vu.DefectActualMesoscopicQuotientTaylor
open Vu.DefectActualMesoscopicQuadraticBias Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualMesoscopicConditionalBias Vu.DefectActualMesoscopicCompression
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicCenteredQuotients
variable (S:Type*)[Fintype S]
def centered (L:ℂ→ℂ→ℂ):Prop:=∀q (X:S→ℂ),(𝔼 s:S,X s)=0→(𝔼 s:S,L q (X s))=0
theorem Lavg :centered S L₀:=by
 intro q X h;unfold L₀ Vu.DefectMesoscopicGlobalTaylor.inner
 simp only [←Finset.expect_div,Finset.expect_sub_distrib,Finset.expect_add_distrib,←Finset.mul_expect,star_avg,h,star_zero,mul_zero,add_zero,sub_zero,zero_div]
theorem Savg :centered S (fun q x=>-((lin q x).re:ℂ)):=by
 intro q X h;have hl:=lin_avg q X h
 simp_rw [Complex.re_eq_add_conj];change (𝔼 s:S,-((lin q (X s)+star (lin q (X s)))/2))=0
 simp only [Finset.expect_neg_distrib,←Finset.expect_div,Finset.expect_add_distrib,star_avg,hl,star_zero,add_zero,zero_div,neg_zero]
theorem Pavg (f g:ℂ→ℂ){L M:ℂ→ℂ→ℂ}(hL:centered S L)(hM:centered S M):centered S (prodL f g L M):=by
 intro q X h;unfold prodL;simp only [Finset.expect_add_distrib,←Finset.expect_mul,←Finset.mul_expect,hL q X h,hM q X h,mul_zero,zero_mul,add_zero]
theorem Cavg {L:ℂ→ℂ→ℂ}(hL:centered S L):centered S (fun q x=>star (L q x)):=by
 intro q X h;rw [star_avg,hL q X h,star_zero]
theorem both:∃L M:ℂ→ℂ→ℂ,jet h₁ L 2 10 46 ∧centered S L ∧jet h₂ M 2 10 46 ∧centered S M:=by
 have F:jet T₀ L₀ 1 2 6:=⟨Vu.DefectActualMesoscopicQuotientFactors.cap,Vu.DefectActualMesoscopicQuotientFactors.lip,Vu.DefectActualMesoscopicQuotientFactors.bound⟩
 have H:jet test lin 1 2 6:=⟨Vu.DefectMesoscopicInversionTest.cap,lipschitz,Vu.DefectMesoscopicGlobalTaylor.bound⟩
 have a₁:=prod (prod (cj F) Sjet) H
 have a₂:=prod (prod F Sjet) H
 norm_num at a₁ a₂
 rw [show h₁=fun q=>star (T₀ q)*(S₀ q:ℂ)*test q from funext (fun q=>(Vu.DefectActualMesoscopicQuotientFactors.actual q).1),
    show h₂=fun q=>T₀ q*(S₀ q:ℂ)*test q from funext (fun q=>(Vu.DefectActualMesoscopicQuotientFactors.actual q).2)]
 exact ⟨_,_,a₁,Pavg S _ _ (Pavg S _ _ (Cavg S (Lavg S)) (Savg S)) (fun q X h=>lin_avg q X h),a₂,Pavg S _ _ (Pavg S _ _ (Lavg S) (Savg S)) (fun q X h=>lin_avg q X h)⟩
variable {S}
theorem point {f:ℂ→ℂ}{L:ℂ→ℂ→ℂ}(F:jet f L 2 10 46)(a b c x y z:ℂ)(M:ℝ)(ha:‖a‖≤M)(hb:‖b‖≤M)(hc:‖c‖≤M):
 ‖f (detₛ x y z)-f (detₛ a b c)-L (detₛ a b c) (linear a b c x y z)‖
 ≤(10+276*M^2)*energy x y z a b c:=by
 have id:detₛ x y z=detₛ a b c+linear a b c x y z+quad a b c x y z:=by unfold detₛ linear quad;ring
 rw [id]
 have hsplit(q l r:ℂ):‖f (q+l+r)-f q-L q l‖≤10*‖r‖+46*‖l‖^2:=by
   rw [show f (q+l+r)-f q-L q l=(f (q+l+r)-f (q+l))+(f (q+l)-f q-L q l) by ring]
   apply (norm_add_le _ _).trans
   exact add_le_add (by simpa only [add_sub_cancel_left] using F.lip (q+l+r) (q+l)) (F.rem q l)
 apply (hsplit _ _ _).trans
 have hq:‖quad a b c x y z‖≤energy x y z a b c:=by
   apply (norm_sub_le _ _).trans;rw [norm_pow,norm_mul];unfold energy
   nlinarith only [sq_nonneg (‖y-b‖-‖z-c‖),sq_nonneg ‖y-b‖,sq_nonneg ‖z-c‖]
 have hL:‖linear a b c x y z‖≤M*(2*‖x-a‖+‖y-b‖+‖z-c‖):=by
   unfold linear;apply (norm_sub_le _ _).trans;apply (add_le_add_right (norm_sub_le _ _) _).trans
   simp only [norm_mul,Complex.norm_ofNat]
   have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (show 0≤(2:ℝ) by norm_num)) (norm_nonneg (x-a))
   have h2:=mul_le_mul_of_nonneg_right hc (norm_nonneg (y-b))
   have h3:=mul_le_mul_of_nonneg_right hb (norm_nonneg (z-c))
   linarith only [h1,h2,h3]
 have hCs:(2*‖x-a‖+‖y-b‖+‖z-c‖)^2≤6*energy x y z a b c:=by
   unfold energy;nlinarith only [sq_nonneg (‖x-a‖-2*‖y-b‖),sq_nonneg (‖x-a‖-2*‖z-c‖),sq_nonneg (‖y-b‖-‖z-c‖)]
 have hL₂:=pow_le_pow_left₀ (norm_nonneg _) hL 2
 nlinarith only [hq,hL₂,mul_le_mul_of_nonneg_left hCs (sq_nonneg M)]

variable [Nonempty S]
theorem mean {f:ℂ→ℂ}{K:ℂ→ℂ→ℂ}(F:jet f K 2 10 46)(H:centered S K)(x y z:S→ℂ)(a b c:ℂ)(M:ℝ)(ha:‖a‖≤M)(hb:‖b‖≤M)(hc:‖c‖≤M)
 (hx:(𝔼 s:S,x s)=a)(hy:(𝔼 s:S,y s)=b)(hz:(𝔼 s:S,z s)=c):
 ‖(𝔼 s:S,f (detₛ (x s) (y s) (z s)))-f (detₛ a b c)‖≤(10+276*M^2)*(𝔼 s:S,energy (x s) (y s) (z s) a b c):=by
 let q:=detₛ a b c;let t:=fun s=>linear a b c (x s) (y s) (z s)
 have ht:(𝔼 s:S,t s)=0:=by
   simp only [t,linear,Finset.expect_sub_distrib,←Finset.mul_expect,hx,hy,hz,Fintype.expect_const,sub_self,mul_zero]
 have hrew:(𝔼 s:S,f (detₛ (x s) (y s) (z s)))-f q=
   (𝔼 s:S,(f (detₛ (x s) (y s) (z s))-f q-K q (t s))):=by
   simp only [Finset.expect_sub_distrib,Fintype.expect_const,H q t ht,sub_zero]
 rw [Finset.mul_expect];change ‖_-f q‖≤_;rw [hrew]
 apply (RCLike.norm_expect_le (K:=ℝ)).trans;apply Finset.expect_le_expect;intro s _
 exact point F a b c (x s) (y s) (z s) M ha hb hc
theorem graph {N d:ℕ}(G:Vu.DefectUniformGraphEndpoint.RegularGraph N d)(η M:ℝ)(hN:0<N)(hd:0<d)(hη:0<η)
 (hA:‖A N d η (signal G η)‖≤M)(hJ:‖J N d η (signal G η)‖≤M):
 ∀f∈({h₁,h₂}:Set (ℂ→ℂ)),‖(𝔼 s:Pair G,f (detₛ (X G η s) (Y G η s) (Z G η s)))-f (D N d η (signal G η))‖≤
 (10+276*M^2)*(𝔼 s:Pair G,energy (X G η s) (Y G η s) (Z G η s) (A N d η (signal G η)) (J N d η (signal G η)) (J N d η (signal G η))):=by
 haveI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
 obtain ⟨L,K,f,hf,g,hg⟩:=both (Pair G)
 have h:=means G η hN hd hη
 intro k hk
 rcases hk with (rfl|hk)
 · exact mean f hf _ _ _ _ _ _ M hA hJ hJ h.1 h.2.1 h.2.2
 · have eq:k=h₂:=Set.mem_singleton_iff.mp hk
   subst k;exact mean g hg _ _ _ _ _ _ M hA hJ hJ h.1 h.2.1 h.2.2
#print axioms both
#print axioms graph
end Vu.DefectActualMesoscopicCenteredQuotients
