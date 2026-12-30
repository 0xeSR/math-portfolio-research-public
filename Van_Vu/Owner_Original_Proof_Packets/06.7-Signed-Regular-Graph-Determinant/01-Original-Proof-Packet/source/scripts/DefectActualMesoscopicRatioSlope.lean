import scripts.DefectActualMesoscopicDerivativeEnergy
import scripts.DefectActualMesoscopicMaskedMixed
import scripts.DefectActualMesoscopicRejection
/-! The inverse-free numerator times the differentiated TRUE graph
determinant ratio is exactly a sum of three masked terms, to which
the covariance estimate applies with all rejection corrections. -/
noncomputable section
open Filter Set
open scoped BigOperators Classical Topology ComplexConjugate
open Vu.DefectActualRegularSwitchLaw Vu.DefectActualSimpleSwitchRatio Vu.DefectActualMesoscopicCompression
open Vu.DefectActualMesoscopicPhysicalEnergy Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualMesoscopicRejection Vu.DefectActualMesoscopicDerivativeEnergy
open Vu.DefectActualMesoscopicMixedPoint Vu.DefectActualMesoscopicMaskedMixed
open Vu.DefectActualMesoscopicCenteredQuotients Vu.DefectActualMesoscopicQuotientTaylor
open Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicRatioSlope
variable {N d:ℕ}
theorem diff(G:Graph N d)(η:ℝ)(hη:0<η)(s:Pair G):
 DifferentiableAt ℝ (fun t=>X G t s) η ∧DifferentiableAt ℝ (fun t=>Y G t s) η ∧DifferentiableAt ℝ (fun t=>Z G t s) η:=by
 have h(i j):=entr G η hη i j s
 exact ⟨(((((h 0 1).const_sub 1).sub (h 2 3)).add (h 0 3)).add (h 1 2)),((h 0 0).add (h 2 2)).sub ((h 0 2).const_mul 2),((h 1 1).add (h 3 3)).sub ((h 1 3).const_mul 2)⟩
def raw(G:Graph N d)(η:ℝ)(s:Pair G):ℂ:=detₛ (X G η s) (Y G η s) (Z G η s)
theorem eqn(G:Graph N d)(η:ℝ)(hη:0<η)(s:Pair G):
 Dtrue G η s=if legit G s.1 s.2 then raw G η s else 1:=by
 by_cases hs:legit G s.1 s.2
 · rw [if_pos hs];exact (by simpa only [Dtrue,Vu.DefectActualMesoscopicRejection.prop,Equiv.apply_symm_apply] using ratio (prop G s) (fun _=>True) η hη hs (by trivial))
 · rw [if_neg hs];apply graphRatio_reject _ _ _ hη
   change graphOf (restrictedFlip rawFlip (fun _=>True) (prop G s))=_
   have hh:¬Admissible (prop G s):=hs
   simp [restrictedFlip,rawFlip,hh]
def term(G:Graph N d)(η:ℝ)(f:ℂ→ℂ)(u v:ℝ→Pair G→ℂ)(s:Pair G):ℂ:=
 if legit G s.1 s.2 then f (raw G η s)*u η s*speed v η s else 0
theorem point(G:Graph N d)(η:ℝ)(hη:0<η)(s:Pair G)(f:ℂ→ℂ):
 f (Dtrue G η s)*speed (Dtrue G) η s=2*term G η f (X G) (X G) s-term G η f (Y G) (Z G) s-term G η f (Z G) (Y G) s:=by
 have he:(fun t=>Dtrue G t s)=ᶠ[𝓝 η] (fun t=>if legit G s.1 s.2 then raw G t s else 1):=by
   filter_upwards [lt_mem_nhds hη] with t ht;exact eqn G t ht s
 rw [eqn G η hη];unfold speed term
 by_cases hh:legit G s.1 s.2
 · simp only [if_pos hh] at he ⊢
   rw [he.deriv_eq]
   have h:=diff G η hη s
   have hx:HasDerivAt (fun t:ℝ=>X G t s) (deriv (fun t:ℝ=>X G t s) η) η:=h.1.hasDerivAt
   have hy:HasDerivAt (fun t:ℝ=>Y G t s) (deriv (fun t:ℝ=>Y G t s) η) η:=h.2.1.hasDerivAt
   have hz:HasDerivAt (fun t:ℝ=>Z G t s) (deriv (fun t:ℝ=>Z G t s) η) η:=h.2.2.hasDerivAt
   have hp:=((hx.mul hx).sub (hy.mul hz)).deriv
   change f (raw G η s)*((η:ℂ)*deriv (fun t=>X G t s^2-Y G t s*Z G t s) η)=_
   simp only [sq];rw [hp];simp only [speed];ring
 · simp only [if_neg hh] at he ⊢;rw [he.deriv_eq,deriv_const];ring
def cost₁(M v b p:ℝ):ℝ:=(10+276*M^2)*M^2*v+cost M*(v+b+p)
def Bar {S:Type*}[Fintype S](f:S→ℂ):ℂ:=𝔼 s:S,f s
theorem bound(G:Graph N d)(η:ℝ)(hN:0<N)(hd:0<d)(hη:0<η)
 (v b M:ℝ)(hM:0≤M)(hv:∀i j:Fin 4,(𝔼 s:Pair G,‖cen (ent G η i j) s‖^2)≤v)
 (hb:∀i j:Fin 4,(𝔼 s:Pair G,‖Vu.DefectActualMesoscopicPhysicalSlope.physical G η i j s‖^2)≤b)
 (hc:∀F∈({X G,Y G,Z G}:Set (ℝ→Pair G→ℂ)),‖Bar (F η)‖≤M ∧‖Bar (speed F η)‖≤M)
 {f:ℂ→ℂ}{K:ℂ→ℂ→ℂ}(H:jet f K 2 10 46)(Hc:centered (Pair G) K):
 let q:=D N d η (signal G η)
 let X₀:=Bar (X G η);let Y₀:=Bar (Y G η);let Z₀:=Bar (Z G η)
 let X':=Bar (speed (X G) η);let Y':=Bar (speed (Y G) η);let Z':=Bar (speed (Z G) η)
 ‖Bar (fun s=>f (Dtrue G η s)*speed (Dtrue G) η s)-f q*(2*X₀*X'-Y₀*Z'-Z₀*Y')‖≤
 4*cost₁ M (48*v) (16*b) ((2*(d:ℝ)+4)/N):=by
 letI:Nonempty (OrientedEdge G):=Fintype.card_pos_iff.mp (by rw [orientedEdge_card];positivity)
 intro q X₀ Y₀ Z₀ X' Y' Z'
 let B:Set (ℝ→Pair G→ℂ):={X G,Y G,Z G}
 have hx:X G∈B:=by simp [B]
 have hy:Y G∈B:=by simp [B]
 have hz:Z G∈B:=by simp [B]
 have hm:=means G η hN hd hη
 have hbar:q=detₛ X₀ Y₀ Z₀:=by dsimp [q,X₀,Y₀,Z₀,Bar,D];rw [hm.1,hm.2.1,hm.2.2]
 have he: (𝔼 s:Pair G,energy (X G η s) (Y G η s) (Z G η s) X₀ Y₀ Z₀)≤48*v:=by
   dsimp [X₀,Y₀,Z₀,Bar];rw [hm.1,hm.2.1,hm.2.2]
   exact Vu.DefectActualMesoscopicPhysicalEnergy.actual G η v hN hd hη hv
 have hr: (𝔼 s:Pair G,if legit G s.1 s.2 then (0:ℝ) else 1)≤(2*(d:ℝ)+4)/N:=by
   rw [show (𝔼 s:Pair G,if legit G s.1 s.2 then (0:ℝ) else 1)=𝔼 u:OrientedEdge G,𝔼 v:OrientedEdge G,if legit G u v then (0:ℝ) else 1 by simpa only [Finset.univ_product_univ] using Finset.expect_product (Finset.univ:Finset (OrientedEdge G)) Finset.univ (fun s=>if legit G s.1 s.2 then (0:ℝ) else 1)]
   exact (Finset.expect_le_expect (s:=Finset.univ) (fun u _=>one G hd u)).trans_eq (Fintype.expect_const _)
 have hcost:0≤cost M:=by unfold cost;positivity
 have aux(U V:ℝ→Pair G→ℂ)(hu:U∈B)(hv':V∈B)(hU:∀s,‖U η s-Bar (U η)‖≤radius (X G η s) (Y G η s) (Z G η s) X₀ Y₀ Z₀):
   ‖Bar (term G η f U V)-f q*Bar (U η)*Bar (speed V η)‖≤cost₁ M (48*v) (16*b) ((2*(d:ℝ)+4)/N):=by
   have hh:=Vu.DefectActualMesoscopicMaskedMixed.actual H Hc (fun s:Pair G=>legit G s.1 s.2) (X G η) (Y G η) (Z G η) (U η) (speed V η) X₀ Y₀ Z₀ (Bar (U η)) (Bar (speed V η)) M hM rfl rfl rfl rfl rfl (hc _ hx).1 (hc _ hy).1 (hc _ hz).1 (hc _ hu).1 (hc _ hv').2 hU
   rw [hbar];apply hh.trans;unfold cost₁
   exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he (Vu.DefectActualMesoscopicDerivativeEnergy.actual G η b hN hd hη hb V hv')) hr) hcost)
 let C:=cost₁ M (48*v) (16*b) ((2*(d:ℝ)+4)/N)
 have ax:=aux _ _ hx hx (fun s=>(Vu.DefectActualMesoscopicMixedPoint.coords _ _ _ _ _ _).1)
 have ay:=aux _ _ hy hz (fun s=>(Vu.DefectActualMesoscopicMixedPoint.coords _ _ _ _ _ _).2.1)
 have az:=aux _ _ hz hy (fun s=>(Vu.DefectActualMesoscopicMixedPoint.coords _ _ _ _ _ _).2.2)
 have eq:Bar (fun s=> f (Dtrue G η s)*speed (Dtrue G) η s)-f q*(2*X₀*X'-Y₀*Z'-Z₀*Y')=
   2*(Bar (term G η f (X G) (X G))-f q*X₀*X')-(Bar (term G η f (Y G) (Z G))-f q*Y₀*Z')-(Bar (term G η f (Z G) (Y G))-f q*Z₀*Y'):=by
   unfold Bar;simp_rw [point G η hη];simp only [Finset.expect_sub_distrib,←Finset.mul_expect];ring
 rw [eq];apply (norm_sub_le _ _).trans;apply (add_le_add_right (norm_sub_le _ _) _).trans;rw [norm_mul,Complex.norm_ofNat]
 change _≤4*C;change _≤C at ax ay az;linarith only [ax,ay,az]
#print axioms point
#print axioms bound
end Vu.DefectActualMesoscopicRatioSlope
