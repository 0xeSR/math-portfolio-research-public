import R141VarianceEvent
namespace R141SimplexEvent
open Lean.Grind R141Admissible R141L2 R141Polar R141Packing R141HullLocalization
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem hull_coordinate_lower {n:Nat}(S:V (K:=K) n→Prop)(i:Fin n)(l:K)
 (h:∀p,S p→l≤p i)(p:V (K:=K) n)(hp:Hull S p):l≤p i:=by
 induction hp with
 | base hbase=>exact h _ hbase
 | @convex u v θ hθ hθ1 _ _ hu hv=>
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hu hθ
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hv (show 0≤1-θ by grind)
   unfold mix;grind
theorem hull_coordinate_upper {n:Nat}(S:V (K:=K) n→Prop)(i:Fin n)(l:K)
 (h:∀p,S p→p i≤l)(p:V (K:=K) n)(hp:Hull S p):p i≤l:=by
 induction hp with
 | base hbase=>exact h _ hbase
 | @convex u v θ hθ hθ1 _ _ hu hv=>
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hu hθ
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hv (show 0≤1-θ by grind)
   unfold mix;grind
-- The newly inserted x and the existing simplex vertices T have specified
-- coordinate bounds; all homothetic points lie in the new hull, strictly
-- below the old hull. No metric or volume assumption is hidden.
theorem scaled_simplex_enters {n:Nat}(S T:V (K:=K) n→Prop)(x y:V (K:=K) n)
 (i:Fin n)(l a b θ:K)(h0:0≤θ)(h1:θ≤1)
 (hx:x i≤a)(hT:∀p,T p→S p∧p i≤b)(ha:a≤b)
 (hS:∀p,S p→l≤p i)(hsep:θ*b+(1-θ)*a<l)
 (hy:Hull (insert T x) y):
 Hull (insert S x) (mix θ y x)∧¬Hull S (mix θ y x):=by
 have hyNew:Hull (insert S x) y:=hull_mono _ _ (fun p hp=>by
   rcases hp with ht|he
   · exact Or.inl (hT p ht).1
   · exact Or.inr he) y hy
 have hxNew:Hull (insert S x) x:=.base (Or.inr rfl)
 have hcoord:y i≤b:=hull_coordinate_upper _ i b (fun p hp=>by
   rcases hp with ht|he
   · exact (hT p ht).2
   · subst p;grind) y hy
 have ht1:=OrderedRing.mul_le_mul_of_nonneg_left hcoord h0
 have ht2:=OrderedRing.mul_le_mul_of_nonneg_left hx (show 0≤1-θ by grind)
 refine ⟨.convex h0 h1 hyNew hxNew,?_⟩
 intro hold
 have hOld:=hull_coordinate_lower S i l hS _ hold
 unfold mix at hOld
 grind
-- Source constants: 1/32 radius, old hull above -1/8; quarter homothety.
theorem quarter_threshold (a b l θ:K)
 (ha:32*a = -7)(hb:32*b=1)(hl:8*l = -1)(hθ:4*θ=1):
 0≤θ∧θ≤1∧a≤b∧θ*b+(1-θ)*a<l:=by
 have h32:(32:K)≠0:=by grind
 have h4:(4:K)≠0:=by grind
 have he:128*(θ*b+(1-θ)*a)= -20:=by
   have hh:128*(θ*b+(1-θ)*a)=(4*θ)*(32*b)+(4-4*θ)*(32*a):=by grind
   rw[hh,ha,hb,hθ];grind
 have hl2:128*l = -16:=by grind
 constructor
 · grind
 constructor
 · grind
 constructor
 · grind
 · by_cases h:θ*b+(1-θ)*a<l
   · exact h
   · have hh:=OrderedRing.mul_le_mul_of_nonneg_left (show l≤θ*b+(1-θ)*a by grind) (show 0≤(128:K) by grind)
     grind
-- A measurable set wholly entering the hull yields the entire volume as
-- a lower bound on gain. No simplex determinant or affine volume law assumed.
theorem added_volume_lower {X:Type}(P:Volume X K)
 (A B C:X→Prop)(hA:P.valid (indicator A))(hB:P.valid (indicator B))(hC:P.valid (indicator C))
 (hAB:∀x,A x→B x)(hNew:∀x,C x→B x∧¬A x):
 vol P C≤vol P B-vol P A:=by
 have hpoint:∀x,indicator (K:=K) C x+indicator A x≤indicator B x:=by
   intro x
   by_cases hc:C x
   · have h:=hNew x hc
     rw[ind_eq_one _ _ hc,ind_eq_zero _ _ h.2,ind_eq_one _ _ h.1];grind
   · rw[ind_eq_zero _ _ hc]
     by_cases ha:A x
     · rw[ind_eq_one _ _ ha,ind_eq_one _ _ (hAB x ha)];grind
     · rw[ind_eq_zero _ _ ha];have h:=ind_pos (K:=K) B x;grind
 have h:=P.monotone _ _ (P.add _ _ hC hA) hB hpoint
 rw[P.linear_add _ _ hC hA] at h
 unfold vol
 grind

theorem quarter_simplex_volume_gain {n:Nat}(P:Volume (V (K:=K) n) K)
 (S T:V (K:=K) n→Prop)(x:V (K:=K) n)
 (i:Fin n)(l a b θ v:K)
 (ha:32*a= -7)(hb:32*b=1)(hl:8*l= -1)(hθ:4*θ=1)
 (hx:x i≤a)(hT:∀p,T p→S p∧p i≤b)
 (hS:∀p,S p→l≤p i)
 (hold:P.valid (indicator (Hull S)))
 (hnew:P.valid (indicator (Hull (insert S x))))
 (hscaled:P.valid (indicator (fun p=>∃y,Hull (insert T x) y∧p=mix θ y x)))
 (hVolume:v≤vol P (fun p=>∃y,Hull (insert T x) y∧p=mix θ y x)):
 v≤vol P (Hull (insert S x))-vol P (Hull S):=by
 obtain ⟨h0,h1,hab,hsep⟩:=quarter_threshold a b l θ ha hb hl hθ
 have hh:=added_volume_lower P (Hull S) (Hull (insert S x))
   (fun p=>∃y,Hull (insert T x) y∧p=mix θ y x) hold hnew hscaled
   (fun p hp=>hull_insert S x p hp)
   (fun p hp=>by
     obtain ⟨y,hy,he⟩:=hp
     subst p
     exact scaled_simplex_enters S T x y i l a b θ h0 h1 hx hT hab hS hsep hy)
 grind
end R141SimplexEvent
#print axioms R141SimplexEvent.hull_coordinate_lower
#print axioms R141SimplexEvent.hull_coordinate_upper
#print axioms R141SimplexEvent.scaled_simplex_enters
#print axioms R141SimplexEvent.quarter_threshold
#print axioms R141SimplexEvent.added_volume_lower

#print axioms R141SimplexEvent.quarter_simplex_volume_gain
