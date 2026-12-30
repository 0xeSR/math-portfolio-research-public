import R141Standardize
namespace R141Wasserstein
open Lean.Grind R141Admissible R141L2 R141Standardize
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def LipschitzOne (h:K→K):Prop:=∀a b,(h a-h b)*(h a-h b)≤(a-b)*(a-b)
def standardized {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(s:K):Ω→K:=fun ω=>s⁻¹*centered P f ω
theorem mean_square_bound {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f)(s:K)(hs:0≤s)
 (h:second P f≤s*s):P.E f≤s∧-s≤P.E f:=by
 have h1:second P (fun _:Ω=>1)=1:=by
   unfold second square
   have he:(fun _:Ω=>(1:K)*1)=(fun _=>1):=by funext ω;grind
   change P.E (fun _:Ω=>(1:K)*1)=1
   rw[he,E_const P]
 have h2:cross P f (fun _=>1)=P.E f:=by unfold cross;congr 1;funext ω;grind
 have hh:=cross_bound P f (fun _=>1) hf (P.const 1) s 1 hs (by grind) h (by rw[h1];grind)
 rw[h2] at hh
 grind
theorem lipschitz_expectation_difference {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(h:K→K)
 (hf:P.valid f)(hg:P.valid g)(hhf:P.valid (fun ω=>h (f ω)))(hhg:P.valid (fun ω=>h (g ω)))
 (hl:LipschitzOne h)(s:K)(hs:0≤s)
 (hb:second P (fun ω=>f ω-g ω)≤s*s):
 P.E (fun ω=>h (f ω))-P.E (fun ω=>h (g ω))≤s∧
 P.E (fun ω=>h (g ω))-P.E (fun ω=>h (f ω))≤s:=by
 have hd:=domain_sub P.toDomain _ _ hf hg
 have hhd:=domain_sub P.toDomain _ _ hhf hhg
 have hnorm:second P (fun ω=>h (f ω)-h (g ω))≤second P (fun ω=>f ω-g ω):=
   P.monotone _ _ (P.mul _ _ hhd hhd) (P.mul _ _ hd hd) (fun ω=>hl (f ω) (g ω))
 have hnorm':second P (fun ω=>h (f ω)-h (g ω))≤s*s:=by grind
 have hmean:=mean_square_bound P _ hhd s hs hnorm'
 rw[E_sub P _ _ hhf hhg] at hmean
 grind
theorem normalized_test_transfer {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (δ sf sg:K)(hδ:0≤δ)(hsf:0<sf)(hsg:0<sg)
 (hfvar:sdSq P f=sf*sf)(hgvar:sdSq P g=sg*sg)
 (hc:second P (fun ω=>f ω-g ω)≤δ*δ)
 (h:K→K)(hl:LipschitzOne h)
 (hhf:P.valid (fun ω=>h (standardized P f sf ω)))(hhg:P.valid (fun ω=>h (standardized P g sg ω))):
 P.E (fun ω=>h (standardized P f sf ω))-P.E (fun ω=>h (standardized P g sg ω))≤2*δ*sg⁻¹∧
 P.E (fun ω=>h (standardized P g sg ω))-P.E (fun ω=>h (standardized P f sf ω))≤2*δ*sg⁻¹:=by
 have hfv:=P.scale sf⁻¹ _ (center_valid P f hf)
 have hgv:=P.scale sg⁻¹ _ (center_valid P g hg)
 have hn:=normalized_difference P f g hf hg δ sf sg hδ hsf hsg hfvar hgvar hc
 have hs:0≤2*δ*sg⁻¹:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hδ)
    (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
 exact lipschitz_expectation_difference P _ _ h hfv hgv hhf hhg hl _ hs hn
theorem gaussian_test_transfer {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (δ sf sg B:K)(hδ:0≤δ)(hsf:0<sf)(hsg:0<sg)
 (hfvar:sdSq P f=sf*sf)(hgvar:sdSq P g=sg*sg)
 (hc:second P (fun ω=>f ω-g ω)≤δ*δ)
 (G:(K→K)→K)
 (hgood:∀h,LipschitzOne h→P.valid (fun ω=>h (standardized P f sf ω))∧P.valid (fun ω=>h (standardized P g sg ω)))
 (hPoisson:∀h,LipschitzOne h→P.E (fun ω=>h (standardized P g sg ω))-G h≤B∧G h-P.E (fun ω=>h (standardized P g sg ω))≤B):
 ∀h,LipschitzOne h→P.E (fun ω=>h (standardized P f sf ω))-G h≤B+2*δ*sg⁻¹∧
 G h-P.E (fun ω=>h (standardized P f sf ω))≤B+2*δ*sg⁻¹:=by
 intro h hl
 have hh:=normalized_test_transfer P f g hf hg δ sf sg hδ hsf hsg hfvar hgvar hc h hl (hgood h hl).1 (hgood h hl).2
 have hP:=hPoisson h hl
 grind
theorem variance_matching_transfer {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (δ sf sg v c C:K)(hδ:0≤δ)(hsf:0≤sf)(hsg:0≤sg)
 (hfvar:sdSq P f=sf*sf)(hgvar:sdSq P g=sg*sg)
 (hc:second P (fun ω=>f ω-g ω)≤δ*δ)
 (hsmall:2*δ≤sg)(_hcl:0≤c)(_hvl:0≤v)(hvarl:c*v≤sg*sg)(hvaru:sg*sg≤C*v):
 c*v≤4*(sf*sf)∧sf*sf≤4*C*v:=by
 have hh:=sd_difference P f g hf hg δ sf sg hδ hsf hsg hfvar hgvar hc
 have h1:sg≤2*sf:=by grind
 have h2:sf≤2*sg:=by grind
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right h1 hsg
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0≤2*sf by grind)
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right h2 hsf
 have h6:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤2*sg by grind)
 have he1:2*sf*sg=(2*sf)*sg:=rfl
 have he2:2*sg*sf=(2*sg)*sf:=rfl
 have h7:sg*sg≤4*(sf*sf):=by
   have he:sg*sg≤2*sf*sg:=h3
   grind
 have h8:sf*sf≤4*(sg*sg):=by grind
 have h9:=OrderedRing.mul_le_mul_of_nonneg_left hvaru (show 0≤(4:K) by grind)
 grind
end R141Wasserstein
#print axioms R141Wasserstein.mean_square_bound
#print axioms R141Wasserstein.lipschitz_expectation_difference
#print axioms R141Wasserstein.normalized_test_transfer
#print axioms R141Wasserstein.gaussian_test_transfer
#print axioms R141Wasserstein.variance_matching_transfer
