import R141TransferMain
namespace R141LocalizationMoments
open Lean.Grind R141Admissible R141L2 R141Stein R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem fourth_triangle {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)
 (hf:P.valid f)(hg:P.valid g)(a b:K)(ha:0≤a)(hb:0≤b)
 (hfa:fourth P f≤(a*a)*(a*a))(hgb:fourth P g≤(b*b)*(b*b)):
 fourth P (fun ω=>f ω+g ω)≤((a+b)*(a+b))*((a+b)*(a+b)):=by
 have hfg:=product_second_fourth P f g hf hg a b ha hb hfa hgb
 have hff:=P.mul _ _ hf hf
 have hgg:=P.mul _ _ hg hg
 have hfgv:=P.mul _ _ hf hg
 have htwo:P.valid (fun ω=>2*(f ω*g ω)):=P.scale 2 _ hfgv
 have htwo2:second P (fun ω=>2*(f ω*g ω))≤(2*a*b)*(2*a*b):=by
   unfold second square at *
   have he:(fun ω=>2*(f ω*g ω)*(2*(f ω*g ω)))=(fun ω=>(4:K)*((f ω*g ω)*(f ω*g ω))):=by funext ω;grind
   change P.E (fun ω=>2*(f ω*g ω)*(2*(f ω*g ω)))≤_
   rw[he,P.linear_scale _ _ (P.mul _ _ hfgv hfgv)]
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hfg (show 0≤(4:K) by grind)
   grind
 have h12:=triangle_second P (square f) (fun ω=>2*(f ω*g ω)) hff htwo (a*a) (2*a*b) (sq_nonneg a) (by have h:=OrderedRing.mul_nonneg ha hb;grind) hfa htwo2
 have h123:=triangle_second P (fun ω=>square f ω+2*(f ω*g ω)) (square g) (P.add _ _ hff htwo) hgg (a*a+2*a*b) (b*b) (by have h:=OrderedRing.mul_nonneg ha hb;have h':=sq_nonneg a;unfold sq at h';grind) (sq_nonneg b) h12 hgb
 have he:(fun ω=>square f ω+2*(f ω*g ω)+square g ω)=square (fun ω=>f ω+g ω):=by funext ω;unfold square;grind
 rw[he] at h123
 unfold fourth
 have he2:a*a+2*a*b+b*b=(a+b)*(a+b):=by grind
 rwa[he2] at h123
theorem fourth_domination {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)
 (hf:P.valid f)(hg:P.valid g)(h:∀ω,0≤f ω∧f ω≤g ω):
 fourth P f≤fourth P g:=by
 unfold fourth second square
 apply P.monotone _ _ (P.mul _ _ (P.mul _ _ hf hf) (P.mul _ _ hf hf))
   (P.mul _ _ (P.mul _ _ hg hg) (P.mul _ _ hg hg))
 intro ω
 have hf0:0≤f ω:=(h ω).1
 have hfg:= (h ω).2
 have hg0:0≤g ω:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hfg hf0
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hfg hg0
 have hs:f ω*f ω≤g ω*g ω:=by grind
 have hs1:=OrderedRing.mul_le_mul_of_nonneg_right hs (sq_nonneg (f ω))
 have hs2:=OrderedRing.mul_le_mul_of_nonneg_left hs (sq_nonneg (g ω))
 unfold sq at hs1 hs2
 grind
theorem fourth_sum {Ω:Type}(P:Expectation Ω K){n:Nat}(F:Fin n→Ω→K)
 (hF:∀i,P.valid (F i))(a:V (K:=K) n)(ha:∀i,0≤a i)
 (h:∀i,fourth P (F i)≤(a i*a i)*(a i*a i)):
 fourth P (fun ω=>sumV (fun i=>F i ω))≤(sumV a*sumV a)*(sumV a*sumV a):=by
 induction n with
 | zero=>
   simp only[sumV,fourth,second]; unfold square
   have he:(fun _:Ω=>((0:K)*0)*(0*0))=fun _=>0:=by funext ω;grind
   rw[he,E_const P];grind
 | succ n ih=>
   simp only[sumV]
   have hp:=ih (fun i=>F i.castSucc) (fun i=>hF i.castSucc) (fun i=>a i.castSucc) (fun i=>ha i.castSucc) (fun i=>h i.castSucc)
   have hv:=finite_sum_valid P.toDomain (fun i:Fin n=>F i.castSucc) (fun i=>hF i.castSucc)
   have hpos:0≤sumV (fun i:Fin n=>a i.castSucc):=by
     have hh:=sum_le (fun _:Fin n=>(0:K)) (fun i=>a i.castSucc) (fun i=>ha i.castSucc)
     rwa[sum_zero] at hh
   exact fourth_triangle P _ _ hv (hF _) _ _ hpos (ha _) hp (h _)

theorem fourth_event_weight {Ω:Type}(P:Expectation Ω K)(S:Ω→Prop)
 (hS:P.valid (indicator S))(c q:K)(_hc:0≤c)(_hq:0≤q)
 (hprob:P.E (indicator S)≤(q*q)*(q*q)):
 fourth P (fun ω=>c*indicator S ω)≤((c*q)*(c*q))*((c*q)*(c*q)):=by
 have hi:(square (square (fun ω=>c*indicator S ω)))=
     fun ω=>((c*c)*(c*c))*indicator S ω:=by
   funext ω;unfold square
   change ((c*(indicator (K:=K) S ω))*(c*indicator (K:=K) S ω))*((c*indicator (K:=K) S ω)*(c*indicator (K:=K) S ω))=((c*c)*(c*c))*indicator (K:=K) S ω
   by_cases h:S ω
   · rw[ind_eq_one _ _ h];grind
   · rw[ind_eq_zero _ _ h];grind
 unfold fourth second
 rw[hi,P.linear_scale _ _ hS]
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left hprob (sq_nonneg (c*c))
 unfold sq at hh
 grind
theorem fourth_square_domination {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)
 (hf:P.valid f)(hg:P.valid g)(h:∀ω,f ω*f ω≤g ω*g ω):
 fourth P f≤fourth P g:=by
 unfold fourth second square
 apply P.monotone _ _ (P.mul _ _ (P.mul _ _ hf hf) (P.mul _ _ hf hf))
   (P.mul _ _ (P.mul _ _ hg hg) (P.mul _ _ hg hg))
 intro ω
 have ha:=sq_nonneg (f ω);have hb:=sq_nonneg (g ω)
 unfold sq at ha hb
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right (h ω) ha
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (h ω) hb
 grind
theorem empty_event_envelope_fourth {Ω:Type}(P:Expectation Ω K){n:Nat}
 (S:Fin n→Ω→Prop)(hS:∀i,P.valid (indicator (S i)))
 (c q:V (K:=K) n)(hc:∀i,0≤c i)(hq:∀i,0≤q i)
 (hprob:∀i,P.E (indicator (S i))≤(q i*q i)*(q i*q i))
 (f:Ω→K)(hf:P.valid f)
 (hbound:∀ω,f ω*f ω≤sumV (fun i=>c i*indicator (S i) ω)*sumV (fun i=>c i*indicator (S i) ω)):
 fourth P f≤
   (sumV (fun i=>c i*q i)*sumV (fun i=>c i*q i))*(sumV (fun i=>c i*q i)*sumV (fun i=>c i*q i)):=by
 let F:Fin n→Ω→K:=fun i ω=>c i*indicator (S i) ω
 have hF:∀i,P.valid (F i):=fun i=>P.scale _ _ (hS i)
 have hpos:∀i,0≤c i*q i:=fun i=>OrderedRing.mul_nonneg (hc i) (hq i)
 have hfourth:∀i,fourth P (F i)≤((c i*q i)*(c i*q i))*((c i*q i)*(c i*q i)):=fun i=>fourth_event_weight P (S i) (hS i) (c i) (q i) (hc i) (hq i) (hprob i)
 have hsum:=fourth_sum P F hF _ hpos hfourth
 have hDom:=fourth_square_domination P f _ hf (finite_sum_valid P.toDomain F hF) hbound
 grind
end R141LocalizationMoments
#print axioms R141LocalizationMoments.fourth_triangle
#print axioms R141LocalizationMoments.fourth_domination
#print axioms R141LocalizationMoments.fourth_sum

#print axioms R141LocalizationMoments.fourth_event_weight
#print axioms R141LocalizationMoments.fourth_square_domination
#print axioms R141LocalizationMoments.empty_event_envelope_fourth
