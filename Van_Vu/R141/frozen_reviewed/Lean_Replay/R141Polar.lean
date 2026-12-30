import R141SteinMain
namespace R141Polar
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
abbrev V (n:Nat):=Fin n→K
def sumV {n:Nat}(f:V (K:=K) n):K:=match n with
 |0=>0
 |_+1=>sumV (fun i=>f i.castSucc)+f (Fin.last _)
def dot {n:Nat}(p q:V (K:=K) n):K:=sumV (fun i=>p i*q i)
def zeroV {n:Nat}:V (K:=K) n:=fun _=>0
def scale {n:Nat}(a:K)(p:V (K:=K) n):V (K:=K) n:=fun i=>a*p i
def neg {n:Nat}(p:V (K:=K) n):V (K:=K) n:=fun i=> -p i
def add {n:Nat}(p q:V (K:=K) n):V (K:=K) n:=fun i=>p i+q i
def sub {n:Nat}(p q:V (K:=K) n):V (K:=K) n:=fun i=>p i-q i
def mix {n:Nat}(θ:K)(p q:V (K:=K) n):V (K:=K) n:=fun i=>θ*p i+(1-θ)*q i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_add {n:Nat}(f g:V (K:=K) n):sumV (fun i=>f i+g i)=sumV f+sumV g:=by induction n with |zero=>simp[sumV];grind |succ n ih=>simp only[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_scale {n:Nat}(a:K)(f:V (K:=K) n):sumV (fun i=>a*f i)=a*sumV f:=by induction n with |zero=>simp[sumV];grind |succ n ih=>simp only[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_mix {n:Nat}(p u v:V (K:=K) n)(θ:K):dot p (mix θ u v)=θ*dot p u+(1-θ)*dot p v:=by
 unfold dot mix
 have he:(fun i=>p i*(θ*u i+(1-θ)*v i))=fun i=>θ*(p i*u i)+(1-θ)*(p i*v i):=by funext i;grind
 rw[he,sumV_add,sumV_scale,sumV_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_scale {n:Nat}(p y:V (K:=K) n)(θ:K):dot p (scale θ y)=θ*dot p y:=by
 unfold dot scale
 have he:(fun i=>p i*(θ*y i))=fun i=>θ*(p i*y i):=by funext i;grind
 rw[he,sumV_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_neg {n:Nat}(p y:V (K:=K) n):dot p (neg y)=-dot p y:=by
 have he:neg y=scale (-1) y:=by funext i;unfold neg scale;grind
 rw[he,dot_scale];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_add {n:Nat}(p y z:V (K:=K) n):dot p (add y z)=dot p y+dot p z:=by
 unfold dot add
 have he:(fun i=>p i*(y i+z i))=fun i=>p i*y i+p i*z i:=by funext i;grind
 rw[he,sumV_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_sub {n:Nat}(p y z:V (K:=K) n):dot p (sub y z)=dot p y-dot p z:=by
 have he:sub y z=add y (neg z):=by funext i;unfold sub add neg;grind
 rw[he,dot_add,dot_neg];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_comm {n:Nat}(p q:V (K:=K) n):dot p q=dot q p:=by unfold dot;congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_sub_left {n:Nat}(p u y:V (K:=K) n):dot (sub p u) y=dot p y-dot u y:=by rw[dot_comm,dot_sub,dot_comm y p,dot_comm y u]
def Convex {n:Nat}(S:V (K:=K) n→Prop):Prop:=∀p q θ,0≤θ→θ≤1→S p→S q→S (mix θ p q)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem scale_in {n:Nat}(S:V (K:=K) n→Prop)(hS:Convex S)(h0:S zeroV)(y:V (K:=K) n)(hy:S y)(θ:K)(hθ:0≤θ)(hθ':θ≤1):S (scale θ y):=by
 have hh:=hS y zeroV θ hθ hθ' hy h0
 have he:mix θ y zeroV=scale θ y:=by funext i;unfold mix zeroV scale;grind
 rwa[he] at hh
def Capped {n:Nat}(S:V (K:=K) n→Prop)(u:V (K:=K) n)(a:K)(y:V (K:=K) n):Prop:=S y∧dot u y≤a
def Star {n:Nat}(S:V (K:=K) n→Prop)(u:V (K:=K) n):V (K:=K) n→Prop:=Capped S u 3
def PBody {n:Nat}(S:V (K:=K) n→Prop)(p:V (K:=K) n):Prop:=∀y,S y→ -2≤dot p y
def EBody {n:Nat}(S:V (K:=K) n→Prop)(u p:V (K:=K) n):Prop:=
 ∀y,Star S u y→-1*(4:K)⁻¹≤dot (sub p u) y∧dot (sub p u) y≤(4:K)⁻¹
theorem ebody_band {n:Nat}(S:V (K:=K) n→Prop)(u p y:V (K:=K) n)(hp:EBody S u p)(hy:Star S u y):
 dot u y-1*(4:K)⁻¹≤dot p y∧dot p y≤dot u y+(4:K)⁻¹:=by
 have hh:=hp y hy
 rw[dot_sub_left] at hh
 grind
theorem ebody_in_P {n:Nat}(S:V (K:=K) n→Prop)(hS:Convex S)(h0:S zeroV)
 (u p:V (K:=K) n)(hlow:∀y,S y→-1≤dot u y)(hp:EBody S u p):
 PBody S p:=by
 intro y hy
 have hq: (4:K)*(4:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hquarter:(4:K)⁻¹≤1:=by grind
 by_cases h:dot u y≤3
 · have hb:=ebody_band S u p y hp ⟨hy,h⟩
   have hl:=hlow y hy
   grind
 · have hpos:0<dot u y:=by grind
   let θ:K:=3*(dot u y)⁻¹
   have hi:0<(dot u y)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hpos
   have hθ:0<θ:=OrderedRing.mul_pos (by grind) hi
   have hcan:dot u y*(dot u y)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hθ':θ≤1:=by
     unfold θ
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right (show 3≤dot u y by grind) (show 0≤(dot u y)⁻¹ by grind)
     grind
   have hz:=scale_in S hS h0 y hy θ (by grind) hθ'
   have he:dot u (scale θ y)=3:=by rw[dot_scale];unfold θ;grind
   have hband:=ebody_band S u p (scale θ y) hp ⟨hz,by rw[he];grind⟩
   rw[he,dot_scale] at hband
   by_cases hnp:0≤dot p y
   · grind
   · have hh:=OrderedRing.mul_lt_mul_of_pos_left (show dot p y<0 by grind) hθ
     grind
theorem overlap_cap_containment {n:Nat}(S:V (K:=K) n→Prop)(hS:Convex S)(h0:S zeroV)
 (u v p:V (K:=K) n)(a:K)(ha:a≤1)
 (hu:EBody S u p)(hv:EBody S v p)(y:V (K:=K) n)(hy:Capped S v a y):
 Capped S u 2 y:=by
 refine ⟨hy.1,?_⟩
 by_cases h:dot u y≤2
 · exact h
 · have hd:dot v y≤3:=by have hh:=hy.2;grind
   have hb:=ebody_band S v p y hv ⟨hy.1,hd⟩
   have hQuarter:(4:K)*(4:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hp:dot p y≤1+(4:K)⁻¹:=by have hh:=hy.2;grind
   have hpos:0<dot u y:=by grind
   let θ:K:=2*(dot u y)⁻¹
   have hi:0<(dot u y)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hpos
   have hθ:0<θ:=OrderedRing.mul_pos (by grind) hi
   have hcan:dot u y*(dot u y)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have hθ':θ≤1:=by
     unfold θ
     have hm:=OrderedRing.mul_le_mul_of_nonneg_right (show 2≤dot u y by grind) (show 0≤(dot u y)⁻¹ by grind)
     grind
   have hz:=scale_in S hS h0 y hy.1 θ (by grind) hθ'
   have he:dot u (scale θ y)=2:=by rw[dot_scale];unfold θ;grind
   have hband:=ebody_band S u p (scale θ y) hu ⟨hz,by rw[he];grind⟩
   rw[he,dot_scale] at hband
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hp (show 0≤θ by grind)
   have hh2:=OrderedRing.mul_le_mul_of_nonneg_right hθ' (show 0≤1+(4:K)⁻¹ by grind)
   grind
def SymRegion {n:Nat}(S:V (K:=K) n→Prop)(y:V (K:=K) n):Prop:=S y∧S (neg y)
def PolarRadius {n:Nat}(S:V (K:=K) n→Prop)(r:K)(p:V (K:=K) n):Prop:=∀y,S y→-r≤dot p y∧dot p y≤r
theorem P_in_sym_polar {n:Nat}(S:V (K:=K) n→Prop)(p:V (K:=K) n)(hp:PBody S p):
 PolarRadius (SymRegion S) 2 p:=by
 intro y hy
 have h1:=hp y hy.1
 have h2:=hp (neg y) hy.2
 rw[dot_neg] at h2;grind
theorem E_in_polar_cap {n:Nat}(S:V (K:=K) n→Prop)(hS:Convex S)(h0:S zeroV)
 (u p b:V (K:=K) n)(hlow:∀y,S y→-1≤dot u y)(hb:Capped S u 1 b)(hp:EBody S u p):
 PBody S p∧dot p b≤2:=by
 refine ⟨ebody_in_P S hS h0 u p hlow hp,?_⟩
 have hh:=ebody_band S u p b hp ⟨hb.1,by have hh:=hb.2;grind⟩
 have hq:(4:K)*(4:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:=hb.2
 grind
theorem polar_cap_in_section_polar {n:Nat}(S B:V (K:=K) n→Prop)(b p:V (K:=K) n)
 (hp:PBody S p)(hpb:dot p b≤2)
 (hsection:∀v,B v→S (add b v)∧S (sub b v)):
 PolarRadius B 4 p:=by
 intro v hv
 have h1:=hp _ (hsection v hv).1
 have h2:=hp _ (hsection v hv).2
 rw[dot_add] at h1;rw[dot_sub] at h2
 grind
inductive SymHull {n:Nat}(D:V (K:=K) n→Prop):V (K:=K) n→Prop
 | point {x}:D x→SymHull D x
 | opposite {x}:D x→SymHull D (neg x)
 | convex {x y:V (K:=K) n}{θ:K}:0≤θ→θ≤1→SymHull D x→SymHull D y→SymHull D (mix θ x y)
theorem polar_symHull {n:Nat}(D:V (K:=K) n→Prop)(p:V (K:=K) n)(r:K):
 PolarRadius D r p↔PolarRadius (SymHull D) r p:=by
 constructor
 · intro h x hx
   induction hx with
   | point hx=>exact h _ hx
   | opposite hx=>have hh:=h _ hx;rw[dot_neg];grind
   | @convex x y θ hθ hθ' _ _ ih1 ih2=>
     rw[dot_mix]
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left ih1.1 hθ
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left ih2.1 (show 0≤1-θ by grind)
     have h3:=OrderedRing.mul_le_mul_of_nonneg_left ih1.2 hθ
     have h4:=OrderedRing.mul_le_mul_of_nonneg_left ih2.2 (show 0≤1-θ by grind)
     grind
 · intro h x hx;exact h x (.point hx)
theorem E_exact_polar {n:Nat}(S:V (K:=K) n→Prop)(u p:V (K:=K) n):
 EBody S u p↔PolarRadius (SymHull (Star S u)) (4:K)⁻¹ (sub p u):=by
 rw[←polar_symHull]
 unfold EBody PolarRadius
 constructor <;> intro h y hy <;> have hh:=h y hy <;> grind
end R141Polar
#print axioms R141Polar.sumV_add
#print axioms R141Polar.sumV_scale
#print axioms R141Polar.dot_mix
#print axioms R141Polar.dot_scale
#print axioms R141Polar.dot_neg
#print axioms R141Polar.dot_add
#print axioms R141Polar.dot_sub
#print axioms R141Polar.dot_comm
#print axioms R141Polar.dot_sub_left
#print axioms R141Polar.scale_in
#print axioms R141Polar.ebody_band
#print axioms R141Polar.ebody_in_P
#print axioms R141Polar.overlap_cap_containment
#print axioms R141Polar.P_in_sym_polar
#print axioms R141Polar.E_in_polar_cap
#print axioms R141Polar.polar_cap_in_section_polar
#print axioms R141Polar.polar_symHull
#print axioms R141Polar.E_exact_polar
