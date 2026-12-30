import R141AdmissibleCoupling
namespace R141L2
open Lean.Grind R141Admissible R141AdmissibleCoupling
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def square {Ω:Type}(f:Ω→K):Ω→K:=fun ω=>f ω*f ω
def second {Ω:Type}(P:Expectation Ω K)(f:Ω→K):K:=P.E (square f)
def cross {Ω:Type}(P:Expectation Ω K)(f g:Ω→K):K:=P.E (fun ω=>f ω*g ω)
def centered {Ω:Type}(P:Expectation Ω K)(f:Ω→K):Ω→K:=fun ω=>f ω-P.E f
def sdSq {Ω:Type}(P:Expectation Ω K)(f:Ω→K):K:=second P (centered P f)
def sq (x:K):K:=x*x
theorem sq_nonneg (x:K):0≤sq x:=by
 unfold sq
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have hn:0≤ -x:=by grind
   have h2:=OrderedRing.mul_nonneg hn hn
   grind
theorem second_nonnegative {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f):0≤second P f:=by
 have hh:=P.monotone (fun _=>0) (square f) (P.const 0) (P.mul _ _ hf hf)
      (fun ω=>sq_nonneg (f ω))
 rwa[E_const P] at hh
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cross_symm {Ω:Type}(P:Expectation Ω K)(f g:Ω→K):cross P f g=cross P g f:=by
 unfold cross;congr 1;funext ω;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem second_lin {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)(a b:K):
 second P (fun ω=>a*f ω+b*g ω)=a*a*second P f+2*a*b*cross P f g+b*b*second P g:=by
 have he:(square (fun ω=>a*f ω+b*g ω))=
     fun ω=>(a*a)*(f ω*f ω)+(2*a*b)*(f ω*g ω)+(b*b)*(g ω*g ω):=by funext ω;unfold square;grind
 unfold second cross
 rw[he]
 have hff:=P.mul _ _ hf hf
 have hgg:=P.mul _ _ hg hg
 have hfg:=P.mul _ _ hf hg
 have ha:=P.scale (a*a) _ hff
 have hb:=P.scale (b*b) _ hgg
 have hc:=P.scale (2*a*b) _ hfg
 rw[P.linear_add _ _ (P.add _ _ ha hc) hb,P.linear_add _ _ ha hc,
    P.linear_scale _ _ hff,P.linear_scale _ _ hfg,P.linear_scale _ _ hgg]
 rfl
theorem cauchy_squared {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g):
 sq (cross P f g)≤second P f*second P g:=by
 let A:=second P f
 let B:=second P g
 let C:=cross P f g
 have hA:0≤A:=second_nonnegative P f hf
 have hB:0≤B:=second_nonnegative P g hg
 have hpoly:∀a b:K,0≤a*a*A+2*a*b*C+b*b*B:=by
   intro a b
   have hv:=P.add _ _ (P.scale a f hf) (P.scale b g hg)
   have hh:=second_nonnegative P _ hv
   rw[second_lin P f g hf hg] at hh
   exact hh
 by_cases B0:B=0
 · have hC:C=0:=by
     by_cases hz:C=0
     · exact hz
     · have hp:=hpoly 1 (-(A+1)*(2*C)⁻¹)
       have he:(2*C)*(2*C)⁻¹=1:=Field.mul_inv_cancel (by grind)
       rw[B0] at hp
       have hex:1*1*A+2*1*(-(A+1)*(2*C)⁻¹)*C+(-(A+1)*(2*C)⁻¹)*(-(A+1)*(2*C)⁻¹)*0 = -1:=by grind
       rw[hex] at hp
       grind
   change C*C≤A*B;rw[B0,hC];grind
 · have h:=hpoly B (-C)
   have he:B*B*A+2*B*(-C)*C+(-C)*(-C)*B=B*(A*B-C*C):=by grind
   rw[he] at h
   have hp:0<B:=by grind
   have hh:= (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp (a:=0) (b:=A*B-C*C)).1 (by grind)
   change C*C≤A*B
   grind
theorem cross_bound {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (s t:K)(hs:0≤s)(ht:0≤t)(hfs:second P f≤s*s)(hgt:second P g≤t*t):
 cross P f g≤s*t∧-(s*t)≤cross P f g:=by
 have hA:=second_nonnegative P f hf
 have hB:=second_nonnegative P g hg
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hfs hB
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hgt (sq_nonneg s)
 have hh:=cauchy_squared P f g hf hg
 unfold sq at hh h2
 have he:(s*s)*(t*t)=(s*t)*(s*t):=by grind
 rw[he] at h2
 have hst:0≤s*t:=OrderedRing.mul_nonneg hs ht
 constructor
 · by_cases h:cross P f g≤s*t
   · exact h
   · have hp:0<cross P f g:=by grind
     have ha:=OrderedRing.mul_lt_mul_of_pos_left (show s*t<cross P f g by grind) hp
     have hb:=OrderedRing.mul_le_mul_of_nonneg_right (show s*t≤cross P f g by grind) hst
     have he:cross P f g*(s*t)=(s*t)*cross P f g:=by grind
     rw[he] at ha
     grind
 · by_cases h:-(s*t)≤cross P f g
   · exact h
   · have hp:0< -cross P f g:=by grind
     have ha:=OrderedRing.mul_lt_mul_of_pos_left (show s*t< -cross P f g by grind) hp
     have hb:=OrderedRing.mul_le_mul_of_nonneg_right (show s*t≤ -cross P f g by grind) hst
     have he:(-cross P f g)*(s*t)=(s*t)*(-cross P f g):=by grind
     have he2:(-cross P f g)*(-cross P f g)=cross P f g*cross P f g:=by grind
     rw[he,he2] at ha
     grind
theorem triangle_second {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (s t:K)(hs:0≤s)(ht:0≤t)(hfs:second P f≤s*s)(hgt:second P g≤t*t):
 second P (fun ω=>f ω+g ω)≤(s+t)*(s+t):=by
 have h:=second_lin P f g hf hg 1 1
 have he:(fun ω=>(1:K)*f ω+1*g ω)=(fun ω=>f ω+g ω):=by funext ω;grind
 rw[he] at h
 have hh:=(cross_bound P f g hf hg s t hs ht hfs hgt).1
 grind
theorem nonneg_root_le (x y:K)(_hx:0≤x)(hy:0≤y)(hs:x*x≤y*y):x≤y:=by
 by_cases h:x≤y
 · exact h
 · have hp:0<x:=by grind
   have ha:=OrderedRing.mul_lt_mul_of_pos_left (show y<x by grind) hp
   have hb:=OrderedRing.mul_le_mul_of_nonneg_right (show y≤x by grind) hy
   have he:x*y=y*x:=by grind
   rw[he] at ha;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem center_valid {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f):P.valid (centered P f):=
 domain_sub P.toDomain f (fun _=>P.E f) hf (P.const _)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem center_second {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f):
 sdSq P f=second P f-(P.E f)*(P.E f):=by
 unfold sdSq centered
 have hh:=second_lin P f (fun _=>1) hf (P.const 1) 1 (-P.E f)
 have he:(fun ω=>(1:K)*f ω+-P.E f*1)=(fun ω=>f ω-P.E f):=by funext ω;grind
 rw[he] at hh
 have he2:second P (fun _=>1)=1:=by
   unfold second square
   have he:(fun _:Ω=>(1:K)*1)=(fun _=>1):=by funext ω;grind
   change P.E (fun _:Ω=>(1:K)*1)=1
   rw[he,E_const P]
 have he3:cross P f (fun _=>1)=P.E f:=by unfold cross;congr 1;funext ω;grind
 rw[he2,he3] at hh;grind
theorem center_contract {Ω:Type}(P:Expectation Ω K)(f:Ω→K)(hf:P.valid f):
 sdSq P f≤second P f:=by rw[center_second P f hf];have hh:=sq_nonneg (P.E f);unfold sq at hh;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem center_sub {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g):
 centered P (fun ω=>f ω-g ω)=(fun ω=>centered P f ω-centered P g ω):=by
 funext ω;unfold centered;rw[E_sub P f g hf hg];grind
end R141L2
#print axioms R141L2.sq_nonneg
#print axioms R141L2.second_nonnegative
#print axioms R141L2.cross_symm
#print axioms R141L2.second_lin
#print axioms R141L2.cauchy_squared
#print axioms R141L2.cross_bound
#print axioms R141L2.triangle_second
#print axioms R141L2.nonneg_root_le
#print axioms R141L2.center_valid
#print axioms R141L2.center_second
#print axioms R141L2.center_contract
#print axioms R141L2.center_sub
