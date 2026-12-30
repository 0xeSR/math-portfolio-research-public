import Std
set_option warningAsError true
namespace R188ContactStar
abbrev P := Int×Int
def hex (d x y:Int):Prop:= -d≤x ∧ x≤d ∧ -d≤y ∧ y≤d ∧ -d≤x-y ∧ x-y≤d
/-- Six actual neighbour pairs in the triangulation with primitive legs e1,e2,-e1-e2. -/
def pair (a b:P):Prop:=
  (a=(1,0)∧b=(1,1)) ∨ (a=(0,1)∧b=(1,1)) ∨
  (a=(1,0)∧b=(0,-1)) ∨ (a=(-1,0)∧b=(0,1)) ∨
  (a=(-1,0)∧b=(-1,-1)) ∨ (a=(0,-1)∧b=(-1,-1))
/-- A rational point (x/d,y/d) is in the actual closed star iff it is in one
    of its six elementary triangles. Barycentric weights are integer numerators. -/
theorem star_is_hexagon (d x y:Int)(hd:0<d) : hex d x y ↔
    ∃ a b:P,∃ r s:Int, pair a b ∧ 0≤r ∧ 0≤s ∧ r+s≤d ∧ x=r*a.1+s*b.1 ∧ y=r*a.2+s*b.2 := by
  constructor
  · intro h
    unfold hex at h
    by_cases hx:0≤x
    · by_cases hy:0≤y
      · by_cases hxy:y≤x
        · exact ⟨(1,0),(1,1),x-y,y,Or.inl ⟨rfl,rfl⟩,by omega,hy,by omega,by simp,by simp⟩
        · refine ⟨(0,1),(1,1),y-x,x,Or.inr (Or.inl ⟨rfl,rfl⟩),by omega,hx,by omega,by simp,by simp⟩
      · refine ⟨(1,0),(0,-1),x,-y,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),hx,by omega,by omega,by simp,by simp⟩
    · by_cases hy:0≤y
      · refine ⟨(-1,0),(0,1),-x,y,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),by omega,hy,by omega,by simp,by simp⟩
      · by_cases hxy:x≤y
        · refine ⟨(-1,0),(-1,-1),y-x,-y,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))),by omega,by omega,by omega,by simp;omega,by simp⟩
        · refine ⟨(0,-1),(-1,-1),x-y,-x,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))),by omega,by omega,by omega,by simp,by simp;omega⟩
  · rintro ⟨a,b,r,s,hp,hr,hs,hrs,hx,hy⟩
    unfold pair at hp
    rcases hp with h|h|h|h|h|h <;> obtain ⟨ha,hb⟩:=h <;> subst a <;> subst b <;> simp at hx hy <;> unfold hex <;> omega
/-- Convex-star interval property. Rational interpolation may use arbitrary
    nonnegative weights (common normalization denominator scales by their sum). -/
theorem hex_convex (d x y u v r s:Int)(hr:0≤r)(hs:0≤s)
    (h1:hex d x y)(h2:hex d u v):hex ((r+s)*d) (r*x+s*u) (r*y+s*v) := by
  unfold hex at h1 h2 ⊢
  rcases h1 with ⟨h1a,h1b,h1c,h1d,h1e,h1f⟩
  rcases h2 with ⟨h2a,h2b,h2c,h2d,h2e,h2f⟩
  have ra:=Int.mul_le_mul_of_nonneg_left h1a hr
  have rb:=Int.mul_le_mul_of_nonneg_left h1b hr
  have rc:=Int.mul_le_mul_of_nonneg_left h1c hr
  have rd:=Int.mul_le_mul_of_nonneg_left h1d hr
  have re:=Int.mul_le_mul_of_nonneg_left h1e hr
  have rf:=Int.mul_le_mul_of_nonneg_left h1f hr
  have sa:=Int.mul_le_mul_of_nonneg_left h2a hs
  have sb:=Int.mul_le_mul_of_nonneg_left h2b hs
  have sc:=Int.mul_le_mul_of_nonneg_left h2c hs
  have sd:=Int.mul_le_mul_of_nonneg_left h2d hs
  have se:=Int.mul_le_mul_of_nonneg_left h2e hs
  have sf:=Int.mul_le_mul_of_nonneg_left h2f hs
  have hd:(r+s)*d=r*d+s*d:=by grind
  have hneg1:r*(-d)= -(r*d):=by grind
  have hneg2:s*(-d)= -(s*d):=by grind
  have he:r*(x-y)=r*x-r*y:=by grind
  have hf:s*(u-v)=s*u-s*v:=by grind
  omega
/-- Thus the actual star of a parent vertex contains every rational point
    between any two rational intersections with that star. -/
theorem star_interpolation (d x y u v r s:Int)(hd:0<d)(hr:0≤r)(hs:0≤s)(ht:0<r+s)
    (h1:hex d x y)(h2:hex d u v) : ∃ a b:P, ∃ k l:Int, pair a b ∧ 0≤k ∧ 0≤l ∧ k+l≤(r+s)*d ∧
    r*x+s*u=k*a.1+l*b.1 ∧ r*y+s*v=k*a.2+l*b.2 := by
  apply (star_is_hexagon _ _ _ (Int.mul_pos ht hd)).mp
  exact hex_convex d x y u v r s hr hs h1 h2
#print axioms star_is_hexagon
#print axioms hex_convex
#print axioms star_interpolation
end R188ContactStar
