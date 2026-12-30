import R141LocalizationMoments
namespace R141CrossIncrement
open Lean.Grind R141Admissible R141L2 R141Stein R141Polar R141Packing R141LocalizationMoments
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem dominated_second {Ω:Type}(P:Expectation Ω K)(f g:Ω→K)(hf:P.valid f)(hg:P.valid g)
 (h:∀ω,0≤f ω∧f ω≤g ω):second P f≤second P g:=by
 apply P.monotone _ _ (P.mul _ _ hf hf) (P.mul _ _ hg hg)
 intro ω
 have ha:0≤f ω:=(h ω).1
 have hb:f ω≤g ω:=(h ω).2
 have hc:0≤g ω:=by grind
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hb ha
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hb hc
 grind

theorem dominated_cross {Ω:Type}(P:Expectation Ω K)(f g F G:Ω→K)
 (hf:P.valid f)(hg:P.valid g)(hF:P.valid F)(hG:P.valid G)
 (h:∀ω,0≤f ω∧f ω≤F ω∧0≤g ω∧g ω≤G ω)
 (a b:K)(ha:0≤a)(hb:0≤b)
 (hA:second P F≤a*a)(hB:second P G≤b*b):
 cross P f g≤a*b:=by
 have hdom:cross P f g≤cross P F G:=by
   apply P.monotone _ _ (P.mul _ _ hf hg) (P.mul _ _ hF hG)
   intro ω
   obtain ⟨hf0,hfF,hg0,hgG⟩:=h ω
   have hF0:0≤F ω:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hfF hg0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hgG hF0
   grind
 have hcs:=(cross_bound P F G hF hG a b ha hb hA hB).1
 grind

-- Fubini is an explicit interface: independently sampled x,z, with an
-- independent common sample prefix; f and g may depend jointly on all.
theorem independent_cross_increment {Ω X:Type}
 (P:Expectation Ω K)(U:Expectation X K)(J:Expectation (X×X×Ω) K)
 (a:X→K)(ha:∀x,0≤a x)(hav:U.valid a)
 (F:X→Ω→K)(hF:∀x,P.valid (F x))
 (hFa:∀x,second P (F x)≤a x*a x)
 (f g:X→X→Ω→K)(hf:∀x z,P.valid (f x z))(hg:∀x z,P.valid (g x z))
 (hdom:∀x z ω,0≤f x z ω∧f x z ω≤F x ω∧0≤g x z ω∧g x z ω≤F z ω)
 (hinner:∀x,U.valid (fun z=>cross P (f x z) (g x z)))
 (houter:U.valid (fun x=>U.E (fun z=>cross P (f x z) (g x z))))
 (prodIdentity:J.E (fun p=>f p.1 p.2.1 p.2.2*g p.1 p.2.1 p.2.2)=
   U.E (fun x=>U.E (fun z=>cross P (f x z) (g x z)))):
 J.E (fun p=>f p.1 p.2.1 p.2.2*g p.1 p.2.1 p.2.2)≤U.E a*U.E a:=by
 have hpoint:∀x z,cross P (f x z) (g x z)≤a x*a z:=fun x z=>
   dominated_cross P (f x z) (g x z) (F x) (F z) (hf x z) (hg x z) (hF x) (hF z) (hdom x z) (a x) (a z) (ha x) (ha z) (hFa x) (hFa z)
 have h1:∀x,U.E (fun z=>cross P (f x z) (g x z))≤a x*U.E a:=by
   intro x
   have h:=U.monotone _ _ (hinner x) (U.scale (a x) a hav) (hpoint x)
   rwa[U.linear_scale _ _ hav] at h
 have he:∀x,a x*U.E a=U.E a*a x:=by intro x;grind
 have h2:=U.monotone _ (fun x=>U.E a*a x) houter (U.scale _ _ hav) (fun x=>by rw[←he x];exact h1 x)
 rw[U.linear_scale _ _ hav] at h2
 rw[prodIdentity]
 exact h2
-- Single inserted point: its conditional second moment lower than a(x)^2.
theorem independent_single_increment {Ω X:Type}
 (P:Expectation Ω K)(U:Expectation X K)(J:Expectation (X×Ω) K)
 (a:X→K)(_ha:∀x,0≤a x)(hav:U.valid a)
 (F:X→Ω→K)(hF:∀x,P.valid (F x))
 (hFa:∀x,second P (F x)≤a x*a x)
 (f:X→Ω→K)(hf:∀x,P.valid (f x))
 (hdom:∀x ω,0≤f x ω∧f x ω≤F x ω)
 (hinner:U.valid (fun x=>second P (f x)))
 (prodIdentity:J.E (fun p=>f p.1 p.2*f p.1 p.2)=U.E (fun x=>second P (f x))):
 J.E (fun p=>f p.1 p.2*f p.1 p.2)≤second U a:=by
 rw[prodIdentity]
 apply U.monotone _ _ hinner (U.mul _ _ hav hav)
 intro x
 have h:=dominated_second P (f x) (F x) (hf x) (hF x) (hdom x)
 have h2:=hFa x
 change _≤a x*a x
 grind
end R141CrossIncrement
#print axioms R141CrossIncrement.dominated_second
#print axioms R141CrossIncrement.dominated_cross
#print axioms R141CrossIncrement.independent_cross_increment
#print axioms R141CrossIncrement.independent_single_increment
