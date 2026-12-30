import R141Gram
namespace R141HullLocalization
open Lean.Grind R141Polar R141Packing
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Affine {n:Nat}(f:V (K:=K) n→K):Prop:=∀p q θ,f (mix θ p q)=θ*f p+(1-θ)*f q
inductive Hull {n:Nat}(S:V (K:=K) n→Prop):V (K:=K) n→Prop
 | base {x}:S x→Hull S x
 | convex {x y:V (K:=K) n}{θ:K}:0≤θ→θ≤1→Hull S x→Hull S y→Hull S (mix θ x y)
def insert {n:Nat}(S:V (K:=K) n→Prop)(x:V (K:=K) n)(y:V (K:=K) n):Prop:=S y∨y=x
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hull_mono {n:Nat}(S T:V (K:=K) n→Prop)(h:∀x,S x→T x)(y:V (K:=K) n)(hy:Hull S y):Hull T y:=by
 induction hy with
 | base hx=>exact .base (h _ hx)
 | convex hl hr _ _ ih1 ih2=>exact .convex hl hr ih1 ih2
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hull_insert {n:Nat}(S:V (K:=K) n→Prop)(x y:V (K:=K) n)(hy:Hull S y):Hull (insert S x) y:=
 hull_mono S (insert S x) (fun _ h=>Or.inl h) y hy
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem hull_insert_swap {n:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n):
 Hull (insert (insert S x) z) y↔Hull (insert (insert S z) x) y:=by
 constructor
 · apply hull_mono _ _
   intro a ha;rcases ha with (h|h)|h
   · exact Or.inl (Or.inl h)
   · exact Or.inr h
   · exact Or.inl (Or.inr h)
 · apply hull_mono _ _
   intro a ha;rcases ha with (h|h)|h
   · exact Or.inl (Or.inl h)
   · exact Or.inr h
   · exact Or.inl (Or.inr h)
theorem hull_negative {n:Nat}(S:V (K:=K) n→Prop)(f:V (K:=K) n→K)(hf:Affine f)
 (h:∀x,S x→f x<0)(y:V (K:=K) n)(hy:Hull S y):f y<0:=by
 induction hy with
 | base hx=>exact h _ hx
 | @convex x y θ hθ hθ' _ _ ih1 ih2=>
   rw[hf]
   by_cases hp:0<θ
   · have h1:=OrderedRing.mul_lt_mul_of_pos_left ih1 hp
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show f y≤0 by grind) (show 0≤1-θ by grind)
     grind
   · have hz:θ=0:=by grind
     rw[hz];grind
def Separator {n:Nat}(S:V (K:=K) n→Prop)(y:V (K:=K) n)(f:V (K:=K) n→K):Prop:=
 Affine f∧(∀p,S p→f p<0)∧0≤f y
theorem separator_insert {n:Nat}(S:V (K:=K) n→Prop)(x y:V (K:=K) n)(f:V (K:=K) n→K)
 (hf:Separator S y f)(hy:Hull (insert S x) y):0≤f x:=by
 by_cases h:0≤f x
 · exact h
 · have hh:=hull_negative (insert S x) f hf.1 (fun p hp=>by rcases hp with hS|he;exact hf.2.1 p hS;subst p;grind) y hy
   have hh2:=hf.2.2
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem affine_combination {n:Nat}(f g:V (K:=K) n→K)(hf:Affine f)(hg:Affine g)(a b:K):
 Affine (fun p=>a*f p+b*g p):=by
 intro x y θ
 change a*f (mix θ x y)+b*g (mix θ x y)=θ*(a*f x+b*g x)+(1-θ)*(a*f y+b*g y)
 rw[hf,hg];grind
theorem combined_separates {n:Nat}(S:V (K:=K) n→Prop)(y:V (K:=K) n)
 (f g:V (K:=K) n→K)(hf:Separator S y f)(hg:Separator S y g)
 (a b:K)(ha:0<a)(hb:0≤b):
 Separator S y (fun p=>a*f p+b*g p):=by
 refine ⟨affine_combination f g hf.1 hg.1 a b,?_,?_⟩
 · intro p hp
   have h1:=OrderedRing.mul_lt_mul_of_pos_left (hf.2.1 p hp) ha
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show g p≤0 by have hh:=hg.2.1 p hp;grind) hb
   grind
 · have h1:=OrderedRing.mul_nonneg (show 0≤a by grind) hf.2.2
   have h2:=OrderedRing.mul_nonneg hb hg.2.2
   grind
def SecondChange {n:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n):Prop:=
 ¬Hull S y∧Hull (insert (insert S x) z) y∧(Hull (insert S x) y↔Hull (insert S z) y)
theorem second_change_equiv_nonzero {n:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n):
 indicator (K:=K) (fun p=>¬Hull (insert (insert S x) z) p) y-
 indicator (K:=K) (fun p=>¬Hull (insert S x) p) y-
 indicator (K:=K) (fun p=>¬Hull (insert S z) p) y+
 indicator (K:=K) (fun p=>¬Hull S p) y≠0 ↔ SecondChange S x z y:=by
 classical
 have h1:Hull S y→Hull (insert S x) y:=hull_insert S x y
 have h2:Hull S y→Hull (insert S z) y:=hull_insert S z y
 have h3:Hull (insert S x) y→Hull (insert (insert S x) z) y:=hull_insert (insert S x) z y
 have h4:Hull (insert S z) y→Hull (insert (insert S x) z) y:=fun h=>(hull_insert_swap S x z y).2 (hull_insert (insert S z) x y h)
 unfold SecondChange indicator
 by_cases hbase:Hull S y <;> by_cases hx:Hull (insert S x) y <;> by_cases hz:Hull (insert S z) y <;>
 by_cases hboth:Hull (insert (insert S x) z) y <;> simp[hbase,hx,hz,hboth] at * <;> grind
theorem simultaneous_hull_separator {n:Nat}(S:V (K:=K) n→Prop)(x z y:V (K:=K) n)
 (h:SecondChange S x z y)
 -- Classical strict separation of a point from the compact finite hull.
 (hsep:∀T:V (K:=K) n→Prop, (T=S∨T=insert S x∨T=insert S z)→¬Hull T y→∃f,Separator T y f):
 ∃f,Separator S y f∧0≤f x∧0≤f z:=by
 classical
 by_cases hx:Hull (insert S x) y
 · have hz:=h.2.2.1 hx
   obtain ⟨f,hf⟩:=hsep S (Or.inl rfl) h.1
   exact ⟨f,hf,separator_insert S x y f hf hx,separator_insert S z y f hf hz⟩
 · have hz:¬Hull (insert S z) y:=fun hh=>hx (h.2.2.2 hh)
   obtain ⟨f,hf⟩:=hsep (insert S x) (Or.inr (Or.inl rfl)) hx
   obtain ⟨g,hg⟩:=hsep (insert S z) (Or.inr (Or.inr rfl)) hz
   have hfS:Separator S y f:=⟨hf.1,fun p hp=>hf.2.1 p (Or.inl hp),hf.2.2⟩
   have hgS:Separator S y g:=⟨hg.1,fun p hp=>hg.2.1 p (Or.inl hp),hg.2.2⟩
   have hfx:f x<0:=hf.2.1 x (Or.inr rfl)
   have hgz:g z<0:=hg.2.1 z (Or.inr rfl)
   have hcz:0≤f z:=separator_insert (insert S x) z y f hf h.2.1
   have hbx:0≤g x:=separator_insert (insert S z) x y g hg ((hull_insert_swap S x z y).1 h.2.1)
   let a:K:= -f x
   let b:K:=g x
   let c:K:=f z
   let d:K:= -g z
   have ha:0<a:=by unfold a;grind
   have hd:0<d:=by unfold d;grind
   have hb:0≤b:=hbx
   have hc:0≤c:=hcz
   have hprod:a*d≤b*c:=by
     by_cases hp:a*d≤b*c
     · exact hp
     · let L:=fun p=>(b+d)*f p+(a+c)*g p
       have hs:=combined_separates S y f g hfS hgS (b+d) (a+c) (by grind) (by grind)
       have hx':L x=b*c-a*d:=by unfold L a b c d;grind
       have hz':L z=b*c-a*d:=by unfold L a b c d;grind
       have hneg:∀p,insert (insert S x) z p→L p<0:=by
         intro p hp'
         rcases hp' with (hS|he)|he
         · exact hs.2.1 p hS
         · subst p;rw[hx'];grind
         · subst p;rw[hz'];grind
       have hh:=hull_negative (insert (insert S x) z) L hs.1 hneg y h.2.1
       have hh2:=hs.2.2
       grind
   let L:=fun p=>d*f p+c*g p
   have hs:=combined_separates S y f g hfS hgS d c hd hc
   have hx':L x=b*c-a*d:=by unfold L a b c d;grind
   have hz':L z=0:=by unfold L c d;grind
   exact ⟨L,hs,by rw[hx'];grind,by rw[hz'];grind⟩
end R141HullLocalization
#print axioms R141HullLocalization.hull_mono
#print axioms R141HullLocalization.hull_insert
#print axioms R141HullLocalization.hull_insert_swap
#print axioms R141HullLocalization.hull_negative
#print axioms R141HullLocalization.separator_insert
#print axioms R141HullLocalization.affine_combination
#print axioms R141HullLocalization.combined_separates
#print axioms R141HullLocalization.second_change_equiv_nonzero
#print axioms R141HullLocalization.simultaneous_hull_separator
