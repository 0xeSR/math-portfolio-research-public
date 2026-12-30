import SmartFinslerMain
namespace SmartFinslerGeneral
open Lean.Grind SmartFinsler SmartFinslerCone SmartFinslerJet SmartFinslerProjection SmartFinslerAssembly SmartFinslerMain
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def shift {n:Nat}(x y z:V (K:=K) n):V (K:=K) n:=fun i=>x i+z i-y i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shift_center {n:Nat}(x y:V (K:=K) n):shift x y y=x:=by funext i;unfold shift;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shift_displacement {n:Nat}(x y z:V (K:=K) n):sub (shift x y z) z=sub x y:=by funext i;unfold shift sub;grind
def TouchAbove {n:Nat}(S:V (K:=K) n→Prop)(u φ:V (K:=K) n→K)(x:V (K:=K) n):Prop:=
 S x∧∀z,S z→u z-φ z≤u x-φ x
def SupConvolution {n:Nat}(A B:V (K:=K) n→Prop)(u v P:V (K:=K) n→K):Prop:=
 ∀x,A x→(∀y,B y→u y-P (sub x y)≤v x)∧∃y,B y∧u y-P (sub x y)=v x
theorem supconvolution_shift_touch {n:Nat}
 (A B S:V (K:=K) n→Prop)(u v P φ:V (K:=K) n→K)
 (hC:SupConvolution A B u v P)(x y:V (K:=K) n)(_hx:A x)(hy:B y)
 (hmax:u y-P (sub x y)=v x)(ht:TouchAbove S v φ x)
 (hS:∀z,S z→A z):
 TouchAbove (fun z=>B z∧S (shift x y z)) u (fun z=>φ (shift x y z)) y:=by
 constructor
 · exact ⟨hy,by rw[shift_center];exact ht.1⟩
 · intro z hz
   have h1:=(hC (shift x y z) (hS _ hz.2)).1 z hz.1
   rw[shift_displacement] at h1
   have h2:=ht.2 _ hz.2
   change u z-φ (shift x y z)≤u y-φ (shift x y y)
   rw[shift_center]
   grind
theorem supconvolution_touch_exists {n:Nat}
 (A B S:V (K:=K) n→Prop)(u v P φ:V (K:=K) n→K)
 (hC:SupConvolution A B u v P)(x:V (K:=K) n)(hx:A x)
 (ht:TouchAbove S v φ x)(hS:∀z,S z→A z):
 ∃y,B y∧TouchAbove (fun z=>B z∧S (shift x y z)) u (fun z=>φ (shift x y z)) y:=by
 obtain ⟨y,hy,hm⟩:=(hC x hx).2
 exact ⟨y,hy,supconvolution_shift_touch A B S u v P φ hC x y hx hy hm ht hS⟩
-- The full comparison proof uses the Lipschitz case for approximants,
-- actual uniform convergence, and k-down-to-zero cone convergence.
theorem all_continuous_cone_comparison {X:Type}
 (S B:X→Prop)(u:X→K)(C:K→X→K)
 (hmax:∀k,0≤k→∃y,B y∧∀z,B z→u z-C k z≤u y-C k y)
 (hpositive:∀k,0<k→∀ε,0<ε→∃v,
    Approximates S u v ε∧Approximates B u v ε∧Compare S B v (C k))
 (hzero:∀ε,0<ε→∃k,0<k∧Approximates S (C 0) (C k) ε∧Approximates B (C 0) (C k) ε):
 ∀k,0≤k→Compare S B u (C k):=by
 have hpos:∀k,0<k→Compare S B u (C k):=by
   intro k hk
   exact compare_limit_fixed_cone S B u (C k) (hmax k (by grind)) (hpositive k hk)
 intro k hk
 by_cases hp:0<k
 · exact hpos k hp
 · have h:k=0:=by grind
   subst k
   apply compare_limit_fixed_function S B u (C 0) (hmax 0 (by grind))
   intro ε he
   obtain ⟨k,hk,h1,h2⟩:=hzero ε he
   exact ⟨C k,h1,h2,hpos k hk⟩
-- Exact essential-supremum gluing, with the null-set/gradient coincidence
-- regarded as the standard differentiation interface.
def EnergyBound {X:Type}(S:X→Prop)(E:X→K)(M:K)(null:(X→Prop)→Prop):Prop:=
 null (fun x=>S x∧M<E x)
theorem energy_glue {X:Type}(S:X→Prop)(u v Eu Ev:X→K)(M:K)
 (null:(X→Prop)→Prop)
 (hmono:∀A B,(∀x,A x→B x)→null B→null A)
 (hunion:∀A B,null A→null B→null (fun x=>A x∨B x))
 (hless:EnergyBound (fun x=>S x∧v x<u x) Eu M null)
 (hmore:EnergyBound (fun x=>S x∧u x<v x) Eu M null)
 (hequal: null (fun x=>S x∧u x=v x∧Eu x≠Ev x))
 (hv:EnergyBound S Ev M null):
 EnergyBound S Eu M null:=by
 unfold EnergyBound at hless hmore hv ⊢
 apply hmono _ _ _ (hunion _ _ (hunion _ _ hless hmore) (hunion _ _ hequal hv))
 intro x hx
 by_cases hl:v x<u x
 · exact Or.inl (Or.inl ⟨⟨hx.1,hl⟩,hx.2⟩)
 · by_cases hm:u x<v x
   · exact Or.inl (Or.inr ⟨⟨hx.1,hm⟩,hx.2⟩)
   · have he:u x=v x:=by grind
     by_cases hE:Eu x=Ev x
     · exact Or.inr (Or.inr ⟨hx.1,by rw[←hE];exact hx.2⟩)
     · exact Or.inr (Or.inl ⟨hx.1,he,hE⟩)
end SmartFinslerGeneral
#print axioms SmartFinslerGeneral.shift_center
#print axioms SmartFinslerGeneral.shift_displacement
#print axioms SmartFinslerGeneral.supconvolution_shift_touch
#print axioms SmartFinslerGeneral.supconvolution_touch_exists
#print axioms SmartFinslerGeneral.all_continuous_cone_comparison
#print axioms SmartFinslerGeneral.energy_glue
