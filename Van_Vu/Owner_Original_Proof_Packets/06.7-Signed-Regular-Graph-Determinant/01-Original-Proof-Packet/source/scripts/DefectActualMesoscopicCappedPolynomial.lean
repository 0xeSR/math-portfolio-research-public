import scripts.DefectActualMesoscopicCapTail
/-! On the actual (height-dependent) scalar-cap event, the UNCLIPPED
polynomials in the graph trace have bounded expectations independent of
height and N. Consequently no log-power costs enter the principal
t^{-2} variance through the centered coefficients. -/
noncomputable section
open Filter MeasureTheory Set GeneralizedBulk GeneralizedBulk.Graph GeneralizedBulk.Analysis
open scoped BigOperators Classical Topology
open Vu.DefectCanonicalSourceSpectrum Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicCappedPolynomial
variable {N d:ℕ}[Nonempty (RegularGraph N d)]
def cut(G:Set (RegularGraph N d))(f:RegularGraph N d→ℝ)(B L:ℝ):Set (RegularGraph N d):={g|g∈G ∧ f g<B+L}
theorem finite(G:Set (RegularGraph N d))(f:RegularGraph N d→ℝ)(B L:ℝ)(hB:0≤B)(hL:0≤L)(hf:∀g,0≤f g)(q:ℕ):
 (∫g,if g∈cut G f B L then (1+f g)^q else 0 ∂regularGraphLaw N d)≤
 2^(q-1)*((1+B)^q+∫g,min (goodExcess G f B g) L^q ∂regularGraphLaw N d):=by
 letI:=regularGraphLaw_isProbability N d
 let X:=fun g=>min (goodExcess G f B g) L
 have hx(g):0≤X g:=le_min (goodExcess_nonneg _ _ _ _) hL
 -- A graph height is a norm; for arbitrary signed f below replace it
 -- by a nonnegative function. The positive lower bound is requested at
 -- the point where this proof is applied.
 have hp(g)(hf:0≤f g):(if g∈cut G f B L then (1+f g)^q else 0)≤2^(q-1)*((1+B)^q+X g^q):=by
   by_cases hc:g∈cut G f B L
   · rw [if_pos hc]
     have hc':g∈G ∧ f g<B+L:=hc
     have h₁:f g≤B+X g:=by
       unfold X goodExcess;rw [if_pos hc'.1,min_eq_left (max_le hL (by linarith only [hc'.2]))]
       linarith only [le_max_right 0 (f g-B)]
     exact (pow_le_pow_left₀ (by linarith only [hf]:0≤1+f g) (by linarith only [h₁]) q).trans (add_pow_le (by positivity:0≤1+B) (hx g) q)
   · rw [if_neg hc];have hpos:=hx g;positivity
 have h:=integral_mono (μ:=regularGraphLaw N d) (integrable_finiteUniform_real _) (integrable_finiteUniform_real _) (fun g=>hp g (hf g))
 apply h.trans_eq
 have hi:Integrable (fun g=>X g^q) (regularGraphLaw N d):=integrable_finiteUniform_real _
 rw [integral_const_mul,integral_add (μ:=regularGraphLaw N d) (integrable_const ((1+B)^q)) hi,integral_const,measureReal_univ_eq_one,one_smul]
theorem actual {m:ℕ}(hm:0 < m)(N:ℕ→ℕ)(hn:∀n,0<N n)(hl:Tendsto N atTop atTop)[∀n,Nonempty (RegularGraph (N n) (m+2))]:
 ∃β T B a:ℝ,0<β ∧0<T ∧0<B ∧0<a ∧∃G:(n:ℕ)→Set (RegularGraph (N n) (m+2)),(∀n,MeasurableSet (G n)) ∧
 ∀q:ℕ,∃C:ℝ,0<C ∧∀ᶠ n in atTop,(regularGraphLaw (N n) (m+2)).real (G n)ᶜ≤T*(N n:ℝ)^(-β) ∧
 ∀η:ℝ,0<η→η≤1→1≤(N n:ℝ)*η→let L:=a*(logarithmicCap (N n):ℝ);let f:=fun g=>‖signal (localGraph g) η‖
 (∫g,if g∈cut (G n) f B L then (1+f g)^q else 0 ∂regularGraphLaw (N n) (m+2))≤C ∧
 L^q*(regularGraphLaw (N n) (m+2)).real {g | g∈G n ∧ B+L≤f g}≤C:=by
 obtain ⟨β,T,B,a,hβ,hT,hB,ha,G,hG,h⟩:=Vu.DefectActualMesoscopicCapTail.actual hm N hn hl
 refine ⟨β,T,B,a,hβ,hT,hB,ha,G,hG,?_⟩;intro q
 obtain ⟨C,hC,H⟩:=h q
 refine ⟨max C (2^(q-1)*((1+B)^q+C)),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
 filter_upwards [H] with n hn'
 refine ⟨hn'.1,?_⟩;intro η hη hη₁ ht L f
 have hh:=hn'.2 η hη hη₁ ht
 exact ⟨((finite (G n) f B L hB.le (by dsimp [L];positivity) (fun g=>norm_nonneg _) q).trans (mul_le_mul_of_nonneg_left (add_le_add_left hh.1 _) (by positivity))).trans (le_max_right _ _),hh.2.trans (le_max_left _ _)⟩
#print axioms actual
end Vu.DefectActualMesoscopicCappedPolynomial
