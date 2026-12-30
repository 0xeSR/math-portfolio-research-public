import R141L2
namespace R141Standardize
open Lean.Grind R141Admissible R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem second_scale {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f)(a:K):
 second P (fun ω=>a*f ω)=a*a*second P f:=by
 unfold second
 have he:square (fun ω=>a*f ω)=(fun ω=>a*a*(f ω*f ω)):=by funext ω;unfold square;grind
 rw[he,P.linear_scale _ _ (P.mul _ _ hf hf)];rfl
theorem centered_difference_bound {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (δ:K)(h:second P (fun ω=>f ω-g ω)≤δ*δ):
 second P (fun ω=>centered P f ω-centered P g ω)≤δ*δ:=by
 rw[←center_sub P f g hf hg]
 have hh:=center_contract P _ (domain_sub P.toDomain f g hf hg)
 unfold sdSq at hh
 grind
theorem sd_difference {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (δ sf sg:K)(hδ:0≤δ)(hsf:0≤sf)(hsg:0≤sg)
 (hfvar:sdSq P f=sf*sf)(hgvar:sdSq P g=sg*sg)
 (h:second P (fun ω=>f ω-g ω)≤δ*δ):
 sf≤sg+δ∧sg≤sf+δ:=by
 have hc:=centered_difference_bound P f g hf hg δ h
 have hfC:=center_valid P f hf
 have hgC:=center_valid P g hg
 have hdiff:=domain_sub P.toDomain _ _ hfC hgC
 have hdiff2:=domain_sub P.toDomain _ _ hgC hfC
 have he:(fun ω=>centered P g ω+(centered P f ω-centered P g ω))=centered P f:=by funext ω;grind
 have he2:(fun ω=>centered P f ω+(centered P g ω-centered P f ω))=centered P g:=by funext ω;grind
 have hsym:second P (fun ω=>centered P g ω-centered P f ω)=
    second P (fun ω=>centered P f ω-centered P g ω):=by
   unfold second square;congr 1;funext ω;grind
 have hcf:second P (centered P f)=sf*sf:=hfvar
 have hcg:second P (centered P g)=sg*sg:=hgvar
 have h1:=triangle_second P _ _ hgC hdiff sg δ hsg hδ (by rw[hcg];grind) hc
 have hc2:second P (fun ω=>centered P g ω-centered P f ω)≤δ*δ:=by rw[hsym];exact hc
 have h2:=triangle_second P _ _ hfC hdiff2 sf δ hsf hδ (by rw[hcf];grind) hc2
 rw[he,hcf] at h1;rw[he2,hcg] at h2
 exact ⟨nonneg_root_le sf (sg+δ) hsf (by grind) h1,nonneg_root_le sg (sf+δ) hsg (by grind) h2⟩
theorem normalized_difference {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (δ sf sg:K)(hδ:0≤δ)(hsf:0<sf)(hsg:0<sg)
 (hfvar:sdSq P f=sf*sf)(hgvar:sdSq P g=sg*sg)
 (h:second P (fun ω=>f ω-g ω)≤δ*δ):
 second P (fun ω=>sf⁻¹*centered P f ω-sg⁻¹*centered P g ω)≤
    (2*δ*sg⁻¹)*(2*δ*sg⁻¹):=by
 have hs:=sd_difference P f g hf hg δ sf sg hδ (by grind) (by grind) hfvar hgvar h
 have hc:=centered_difference_bound P f g hf hg δ h
 have hfC:=center_valid P f hf
 have hgC:=center_valid P g hg
 have hdiff:=domain_sub P.toDomain _ _ hfC hgC
 let a:=sf⁻¹-sg⁻¹
 let b:=δ*sg⁻¹
 have hb:0≤b:=OrderedRing.mul_nonneg hδ (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
 have hsf':sf*sf⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hsg':sg*sg⁻¹=1:=Field.mul_inv_cancel (by grind)
 have ha:a*sf=(sg-sf)*sg⁻¹:=by unfold a;grind
 have hdelta: (sg-sf)*(sg-sf)≤δ*δ:=by
   have h1:sg-sf≤δ:=by grind
   have h2:-(sg-sf)≤δ:=by grind
   by_cases hx:0≤sg-sf
   · have hh1:=OrderedRing.mul_le_mul_of_nonneg_left h1 hx
     have hh2:=OrderedRing.mul_le_mul_of_nonneg_left h1 hδ
     have he:(sg-sf)*δ=δ*(sg-sf):=by grind
     rw[he] at hh1;grind
   · have hx':0≤-(sg-sf):=by grind
     have hh1:=OrderedRing.mul_le_mul_of_nonneg_left h2 hx'
     have hh2:=OrderedRing.mul_le_mul_of_nonneg_left h2 hδ
     have he:-(sg-sf)*δ=δ*(-(sg-sf)):=by grind
     have he2:-(sg-sf)*(-(sg-sf))=(sg-sf)*(sg-sf):=by grind
     rw[he,he2] at hh1;grind
 have hfCvar:second P (centered P f)=sf*sf:=hfvar
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hdelta (sq_nonneg sg⁻¹)
 unfold sq at hmul
 have hfirst:second P (fun ω=>a*centered P f ω)≤b*b:=by
   rw[second_scale P _ hfC a,hfCvar]
   have he:a*a*(sf*sf)=(a*sf)*(a*sf):=by grind
   rw[he,ha]
   have he2:(sg-sf)*sg⁻¹*((sg-sf)*sg⁻¹)=(sg-sf)*(sg-sf)*(sg⁻¹*sg⁻¹):=by grind
   rw[he2]
   unfold b
   have he3:δ*sg⁻¹*(δ*sg⁻¹)=δ*δ*(sg⁻¹*sg⁻¹):=by grind
   rwa[he3]
 have hsecond:second P (fun ω=>sg⁻¹*(centered P f ω-centered P g ω))≤b*b:=by
   rw[second_scale P _ hdiff sg⁻¹]
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hc (sq_nonneg sg⁻¹)
   unfold sq at hmul
   unfold b
   have he:δ*sg⁻¹*(δ*sg⁻¹)=sg⁻¹*sg⁻¹*(δ*δ):=by grind
   rwa[he]
 have hh:=triangle_second P _ _ (P.scale a _ hfC) (P.scale sg⁻¹ _ hdiff) b b hb hb hfirst hsecond
 have he:(fun ω=>a*centered P f ω+sg⁻¹*(centered P f ω-centered P g ω))=
   (fun ω=>sf⁻¹*centered P f ω-sg⁻¹*centered P g ω):=by funext ω;unfold a;grind
 rw[he] at hh
 have hb2:b+b=2*δ*sg⁻¹:=by unfold b;grind
 rwa[hb2] at hh
end R141Standardize
#print axioms R141Standardize.second_scale
#print axioms R141Standardize.centered_difference_bound
#print axioms R141Standardize.sd_difference
#print axioms R141Standardize.normalized_difference
