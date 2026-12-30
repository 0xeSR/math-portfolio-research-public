import GilbertQ3
namespace GilbertMetricGlue
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
variable {V:Type}
structure PM (A:V→Prop)(d:V→V→K):Prop where
 zero:∀x,A x→d x x=0
 symm:∀x,A x→∀y,A y→d x y=d y x
 tri:∀x,A x→∀y,A y→∀z,A z→d x z≤d x y+d y z
theorem nonneg {A:V→Prop}{d:V→V→K}(h:PM A d)(x y:V)(hx:A x)(hy:A y):0≤d x y:=by
 have H:=h.tri x hx y hy x hx
 rw[h.zero x hx,←h.symm x hx y hy] at H
 grind
def Shared (A B:V→Prop)(x y:V):Prop:=(A x∧A y)∨(B x∧B y)
def OnOverlap (A B:V→Prop)(x:V):Prop:=A x∧B x
noncomputable def side (A:V→Prop)(dA dB:V→V→K)(x y:V):K:=open Classical in if A x∧A y then dA x y else dB x y
noncomputable def glue (A B:V→Prop)(dA dB:V→V→K)(u v x y:V):K:=open Classical in
 if Shared A B x y then side A dA dB x y else GilbertQ3.minK (side A dA dB x u+side A dA dB u y) (side A dA dB x v+side A dA dB v y)
variable {A B:V→Prop}{dA dB:V→V→K}
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem side_A {x y:V}(hx:A x)(hy:A y):side A dA dB x y=dA x y:=by unfold side;rw[if_pos ⟨hx,hy⟩]
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem side_B (hag:∀x,OnOverlap A B x→∀y,OnOverlap A B y→dA x y=dB x y){x y:V}(hx:B x)(hy:B y):
 side A dA dB x y=dB x y:=by
 unfold side
 by_cases h:A x∧A y
 · rw[if_pos h];exact hag x ⟨h.1,hx⟩ y ⟨h.2,hy⟩
 · rw[if_neg h]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem side_symm (hA:PM A dA)(hB:PM B dB)(hag:∀x,OnOverlap A B x→∀y,OnOverlap A B y→dA x y=dB x y)
 {x y:V}(h:Shared A B x y):side A dA dB x y=side A dA dB y x:=by
 rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
 · rw[side_A hx hy,side_A hy hx];exact hA.symm _ hx _ hy
 · rw[side_B hag hx hy,side_B hag hy hx];exact hB.symm _ hx _ hy
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem side_tri (hA:PM A dA)(hB:PM B dB)(hag:∀x,OnOverlap A B x→∀y,OnOverlap A B y→dA x y=dB x y)
 {x y z:V}(h:(A x∧A y∧A z)∨(B x∧B y∧B z)):
 side A dA dB x z≤side A dA dB x y+side A dA dB y z:=by
 rcases h with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩
 · rw[side_A hx hz,side_A hx hy,side_A hy hz];exact hA.tri _ hx _ hy _ hz
 · rw[side_B hag hx hz,side_B hag hx hy,side_B hag hy hz];exact hB.tri _ hx _ hy _ hz
theorem min_le_both (a b:K):GilbertQ3.minK a b≤a∧GilbertQ3.minK a b≤b:=by
 unfold GilbertQ3.minK
 split <;> grind
omit [Field K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem min_either (a b:K):GilbertQ3.minK a b=a∨GilbertQ3.minK a b=b:=by unfold GilbertQ3.minK;split <;> grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem glue_same (u v:V){x y:V}(h:Shared A B x y):glue A B dA dB u v x y=side A dA dB x y:=by unfold glue;rw[if_pos h]
theorem glue_le (hA:PM A dA)(hB:PM B dB)(hag:∀x,OnOverlap A B x→∀y,OnOverlap A B y→dA x y=dB x y)
 (u v:V)(hMeet:∀k,OnOverlap A B k→k=u∨k=v){x y k:V}(hk:OnOverlap A B k):
 glue A B dA dB u v x y≤side A dA dB x k+side A dA dB k y:=by
 unfold glue
 by_cases h:Shared A B x y
 · rw[if_pos h]
   apply side_tri hA hB hag
   rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
   · exact Or.inl ⟨hx,hk.1,hy⟩
   · exact Or.inr ⟨hx,hk.2,hy⟩
 · rw[if_neg h]
   rcases hMeet k hk with rfl|rfl
   · exact (min_le_both _ _).1
   · exact (min_le_both _ _).2
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem glue_cases (u v:V)(hu:OnOverlap A B u)(hv:OnOverlap A B v)(x y:V):
 (Shared A B x y∧glue A B dA dB u v x y=side A dA dB x y)∨
 ∃k,OnOverlap A B k∧glue A B dA dB u v x y=side A dA dB x k+side A dA dB k y:=by
 by_cases h:Shared A B x y
 · exact Or.inl ⟨h,glue_same u v h⟩
 · right
   have H:=min_either (side A dA dB x u+side A dA dB u y) (side A dA dB x v+side A dA dB v y)
   rcases H with H|H
   · exact ⟨u,hu,by unfold glue;rw[if_neg h];exact H⟩
   · exact ⟨v,hv,by unfold glue;rw[if_neg h];exact H⟩
theorem shared_overlap {x k:V}(hx:A x∨B x)(hk:OnOverlap A B k):Shared A B x k:=by
 rcases hx with hx|hx
 · exact Or.inl ⟨hx,hk.1⟩
 · exact Or.inr ⟨hx,hk.2⟩
theorem glue_tri (hA:PM A dA)(hB:PM B dB)(hag:∀x,OnOverlap A B x→∀y,OnOverlap A B y→dA x y=dB x y)
 (u v:V)(hu:OnOverlap A B u)(hv:OnOverlap A B v)(hMeet:∀k,OnOverlap A B k→k=u∨k=v)
 {x y z:V}(hx:A x∨B x)(hy:A y∨B y)(hz:A z∨B z):
 glue A B dA dB u v x z≤glue A B dA dB u v x y+glue A B dA dB u v y z:=by
 rcases glue_cases (dA:=dA) (dB:=dB) u v hu hv x y with ⟨sxy,exy⟩|⟨k1,hk1,exy⟩ <;>
   rcases glue_cases (dA:=dA) (dB:=dB) u v hu hv y z with ⟨syz,eyz⟩|⟨k2,hk2,eyz⟩ <;> rw[exy,eyz]
 · by_cases hyK:OnOverlap A B y
   · exact glue_le hA hB hag u v hMeet hyK
   · have hall:(A x∧A y∧A z)∨(B x∧B y∧B z):=by unfold Shared at sxy syz;unfold OnOverlap at hyK;grind
     have hs:Shared A B x z:=by unfold Shared;grind
     rw[glue_same u v hs]
     exact side_tri hA hB hag hall
 · have H1:=glue_le hA hB hag u v hMeet (x:=x) (y:=z) hk2
   have H2:side A dA dB x k2≤side A dA dB x y+side A dA dB y k2:=by
     apply side_tri hA hB hag
     rcases sxy with ⟨a,b⟩|⟨a,b⟩
     · exact Or.inl ⟨a,b,hk2.1⟩
     · exact Or.inr ⟨a,b,hk2.2⟩
   grind
 · have H1:=glue_le hA hB hag u v hMeet (x:=x) (y:=z) hk1
   have H2:side A dA dB k1 z≤side A dA dB k1 y+side A dA dB y z:=by
     apply side_tri hA hB hag
     rcases syz with ⟨a,b⟩|⟨a,b⟩
     · exact Or.inl ⟨hk1.1,a,b⟩
     · exact Or.inr ⟨hk1.2,a,b⟩
   grind
 · have H1:=glue_le hA hB hag u v hMeet (x:=x) (y:=z) hk1
   have H2:side A dA dB k1 z≤side A dA dB k1 k2+side A dA dB k2 z:=by
     apply side_tri hA hB hag
     rcases hz with a|a
     · exact Or.inl ⟨hk1.1,hk2.1,a⟩
     · exact Or.inr ⟨hk1.2,hk2.2,a⟩
   have H3:side A dA dB k1 k2≤side A dA dB k1 y+side A dA dB y k2:=by
     apply side_tri hA hB hag
     rcases hy with a|a
     · exact Or.inl ⟨hk1.1,a,hk2.1⟩
     · exact Or.inr ⟨hk1.2,a,hk2.2⟩
   grind
theorem glue_PM (hA:PM A dA)(hB:PM B dB)(hag:∀x,OnOverlap A B x→∀y,OnOverlap A B y→dA x y=dB x y)
 (u v:V)(hu:OnOverlap A B u)(hv:OnOverlap A B v)(hMeet:∀k,OnOverlap A B k→k=u∨k=v):
 PM (fun x=>A x∨B x) (glue A B dA dB u v)∧
 (∀x,A x→∀y,A y→glue A B dA dB u v x y=dA x y)∧
 (∀x,B x→∀y,B y→glue A B dA dB u v x y=dB x y):=by
 refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
 · intro x hx
   rcases hx with h|h
   · rw[glue_same u v (Or.inl ⟨h,h⟩),side_A h h];exact hA.zero x h
   · rw[glue_same u v (Or.inr ⟨h,h⟩),side_B hag h h];exact hB.zero x h
 · intro x hx y hy
   by_cases h:Shared A B x y
   · have h':Shared A B y x:=by unfold Shared at *;grind
     rw[glue_same u v h,glue_same u v h'];exact side_symm hA hB hag h
   · have h':¬Shared A B y x:=by unfold Shared at *;grind
     unfold glue
     rw[if_neg h,if_neg h']
     have H1:=side_symm hA hB hag (shared_overlap hx hu)
     have H2:=side_symm hA hB hag (shared_overlap hy hu)
     have H3:=side_symm hA hB hag (shared_overlap hx hv)
     have H4:=side_symm hA hB hag (shared_overlap hy hv)
     rw[←H2,←H4,H1,H3]
     congr 1 <;> grind
 · intro x hx y hy z hz;exact glue_tri hA hB hag u v hu hv hMeet hx hy hz
 · intro x hx y hy;rw[glue_same u v (Or.inl ⟨hx,hy⟩),side_A hx hy]
 · intro x hx y hy;rw[glue_same u v (Or.inr ⟨hx,hy⟩),side_B hag hx hy]

noncomputable def twoDist (t:K)(x y:V):K:=open Classical in if x=y then 0 else t
theorem two_metric (u v:V)(t:K)(ht:0≤t):PM (fun x=>x=u∨x=v) (twoDist t):=by
 refine ⟨?_,?_,?_⟩
 · intro x _;unfold twoDist;rw[if_pos rfl]
 · intro x _ y _
   unfold twoDist
   by_cases h:x=y
   · subst y;rw[if_pos rfl]
   · rw[if_neg h,if_neg (Ne.symm h)]
 · intro x hx y hy z hz
   unfold twoDist
   by_cases h:x=z
   · subst z
     rw[if_pos rfl]
     by_cases hh:x=y
     · subst y;simp;grind
     · rw[if_neg hh,if_neg (Ne.symm hh)];grind
   · rw[if_neg h]
     by_cases h1:x=y
     · subst y;rw[if_pos rfl,if_neg h];grind
     · rw[if_neg h1]
       by_cases h2:y=z
       · subst z;rw[if_pos rfl];grind
       · rw[if_neg h2];grind
noncomputable def triDist (u x v:V)(a b t:K)(p q:V):K:=open Classical in
 if p=q then 0 else if (p=u∧q=x)∨(p=x∧q=u) then a else if (p=x∧q=v)∨(p=v∧q=x) then b else t
theorem triple_metric (u x v:V)(hux:u≠x)(hxv:x≠v)(huv:u≠v)(a b t:K)(h: GilbertQ3.Tri a b t):
 PM (fun p=>p=u∨p=x∨p=v) (triDist u x v a b t)∧triDist u x v a b t u x=a∧triDist u x v a b t x v=b∧triDist u x v a b t u v=t:=by
 have e1:triDist u x v a b t u x=a:=by unfold triDist;rw[if_neg hux,if_pos (Or.inl ⟨rfl,rfl⟩)]
 have e2:triDist u x v a b t x u=a:=by unfold triDist;rw[if_neg (Ne.symm hux),if_pos (Or.inr ⟨rfl,rfl⟩)]
 have e3:triDist u x v a b t x v=b:=by unfold triDist;rw[if_neg hxv,if_neg (by grind),if_pos (Or.inl ⟨rfl,rfl⟩)]
 have e4:triDist u x v a b t v x=b:=by unfold triDist;rw[if_neg (Ne.symm hxv),if_neg (by grind),if_pos (Or.inr ⟨rfl,rfl⟩)]
 have e5:triDist u x v a b t u v=t:=by unfold triDist;rw[if_neg huv,if_neg (by grind),if_neg (by grind)]
 have e6:triDist u x v a b t v u=t:=by unfold triDist;rw[if_neg (Ne.symm huv),if_neg (by grind),if_neg (by grind)]
 have e0:∀p,triDist u x v a b t p p=0:=by intro p;unfold triDist;rw[if_pos rfl]
 refine ⟨⟨fun p _=>e0 p,?_,?_⟩,e1,e3,e5⟩
 · intro p hp q hq
   rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> grind
 · intro p hp q hq r hr
   unfold GilbertQ3.Tri at h
   rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl <;> grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem agree_two (hA:PM A dA)(hB:PM B dB)(u v:V)(hu:OnOverlap A B u)(hv:OnOverlap A B v)
 (hMeet:∀k,OnOverlap A B k→k=u∨k=v)(he:dA u v=dB u v):
 ∀p,OnOverlap A B p→∀q,OnOverlap A B q→dA p q=dB p q:=by
 intro p hp q hq
 rcases hMeet p hp with hp'|hp' <;> rcases hMeet q hq with hq'|hq' <;> rw[hp',hq']
 · rw[hA.zero u hu.1,hB.zero u hu.2]
 · exact he
 · rw[hA.symm v hv.1 u hu.1,hB.symm v hv.2 u hu.2];exact he
 · rw[hA.zero v hv.1,hB.zero v hv.2]
theorem parallel_metric (hA:PM A dA)(hB:PM B dB)(u v:V)(hu:OnOverlap A B u)(hv:OnOverlap A B v)
 (hMeet:∀k,OnOverlap A B k→k=u∨k=v)(he:dA u v=dB u v):
 ∃d,PM (fun x=>A x∨B x) d∧(∀x,A x→∀y,A y→d x y=dA x y)∧(∀x,B x→∀y,B y→d x y=dB x y):=
 ⟨_,glue_PM hA hB (agree_two hA hB u v hu hv hMeet he) u v hu hv hMeet⟩
theorem series_metric (hA:PM A dA)(hB:PM B dB)(u x v:V)
 (hu:A u)(hxA:A x)(hxB:B x)(hv:B v)(hux:u≠x)(hxv:x≠v)(huv:u≠v)
 (hMeet:∀k,OnOverlap A B k→k=x)(t:K)(hTri:GilbertQ3.Tri (dA u x) (dB x v) t):
 ∃d,PM (fun x=>A x∨B x) d∧d u v=t∧(∀p,A p→∀q,A q→d p q=dA p q)∧(∀p,B p→∀q,B q→d p q=dB p q):=by
 let C:=fun k=>k=u∨k=x∨k=v
 let dC:=triDist u x v (dA u x) (dB x v) t
 have hC:PM C dC∧dC u x=dA u x∧dC x v=dB x v∧dC u v=t:=triple_metric u x v hux hxv huv _ _ _ hTri
 have hvA:¬A v:=fun h=> hxv ((hMeet v ⟨h,hv⟩).symm)
 have huB:¬B u:=fun h=> hux (hMeet u ⟨hu,h⟩)
 have hM1:∀k,OnOverlap A C k→k=u∨k=x:=by
   intro k hk
   rcases hk.2 with rfl|rfl|rfl
   · exact Or.inl rfl
   · exact Or.inr rfl
   · exact False.elim (hvA hk.1)
 obtain ⟨e,hE,heA,heC⟩:=parallel_metric hA hC.1 u x ⟨hu,Or.inl rfl⟩ ⟨hxA,Or.inr (Or.inl rfl)⟩ hM1 hC.2.1.symm
 let E:=fun k=>A k∨C k
 have hM2:∀k,OnOverlap E B k→k=x∨k=v:=by
   intro k hk
   rcases hk.1 with h|h
   · exact Or.inl (hMeet k ⟨h,hk.2⟩)
   · rcases h with rfl|rfl|rfl
     · exact False.elim (huB hk.2)
     · exact Or.inl rfl
     · exact Or.inr rfl
 have he: e x v=dB x v:=(heC x (Or.inr (Or.inl rfl)) v (Or.inr (Or.inr rfl))).trans hC.2.2.1
 obtain ⟨d,hd,hdE,hdB⟩:=parallel_metric hE hB x v ⟨Or.inl hxA,hxB⟩ ⟨Or.inr (Or.inr (Or.inr rfl)),hv⟩ hM2 he
 have hD:PM (fun k=>A k∨B k) d:=by
   refine ⟨?_,?_,?_⟩
   · intro k hk;exact hd.zero k (by rcases hk with hk|hk;exact Or.inl (Or.inl hk);exact Or.inr hk)
   · intro p hp q hq
     exact hd.symm p (by rcases hp with hp|hp;exact Or.inl (Or.inl hp);exact Or.inr hp) q (by rcases hq with hq|hq;exact Or.inl (Or.inl hq);exact Or.inr hq)
   · intro p hp q hq r hr
     exact hd.tri p (by rcases hp with hp|hp;exact Or.inl (Or.inl hp);exact Or.inr hp) q (by rcases hq with hq|hq;exact Or.inl (Or.inl hq);exact Or.inr hq) r (by rcases hr with hr|hr;exact Or.inl (Or.inl hr);exact Or.inr hr)
 refine ⟨d,hD,?_,?_,hdB⟩
 · exact (hdE u (Or.inl hu) v (Or.inr (Or.inr (Or.inr rfl)))).trans ((heC u (Or.inl rfl) v (Or.inr (Or.inr rfl))).trans hC.2.2.2)
 · intro p hp q hq
   exact (hdE p (Or.inl hp) q (Or.inl hq)).trans (heA p hp q hq)
end GilbertMetricGlue
#print axioms GilbertMetricGlue.glue_PM
#print axioms GilbertMetricGlue.series_metric
