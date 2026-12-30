import R141SliceMain
namespace R141CapNet
open Lean.Grind R141Polar
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def height {n:Nat}(normal:V (K:=K) n)(b:K)(x:V (K:=K) n):K:=b+dot normal x
def Body {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)(x:V (K:=K) n):Prop:=∀a,0≤height (normal a) (off a) x
def Shape {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)(g v:V (K:=K) n):Prop:=
 ∀a,-height (normal a) (off a) g≤dot (normal a) v∧dot (normal a) v≤height (normal a) (off a) g
def Outlined {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)(g:V (K:=K) n)(r:K)(y:V (K:=K) n):Prop:=
 ∀a,-r*height (normal a) (off a) g≤dot (normal a) (sub y g)∧dot (normal a) (sub y g)≤r*height (normal a) (off a) g
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem height_add_scale {n:Nat}(u x v:V (K:=K) n)(b θ:K):
 height u b (add x (scale θ v))=height u b x+θ*dot u v:=by unfold height;rw[dot_add,dot_scale];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem height_sub {n:Nat}(u g h:V (K:=K) n)(b:K):
 dot u (sub g h)=height u b g-height u b h:=by unfold height;rw[dot_sub];grind
theorem body_convex {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K):Convex (Body normal off):=by
 intro x y θ hθ hθ' hx hy a
 unfold height at *
 have h1:=hx a
 have h2:=hy a
 unfold height at h1 h2
 rw[dot_mix]
 have h3:=OrderedRing.mul_nonneg hθ h1
 have h4:=OrderedRing.mul_nonneg (show 0≤1-θ by grind) h2
 grind
theorem shape_actual_symmetry {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)(g v:V (K:=K) n):
 Shape normal off g v↔Body normal off (add g v)∧Body normal off (sub g v):=by
 constructor
 · intro hv
   constructor
   · intro a;have hh:=hv a;unfold height;rw[dot_add];unfold height at hh;grind
   · intro a;have hh:=hv a;unfold height;rw[dot_sub];unfold height at hh;grind
 · rintro ⟨h1,h2⟩ a
   have hh1:=h1 a;have hh2:=h2 a
   unfold height at *;rw[dot_add] at hh1;rw[dot_sub] at hh2;grind
theorem intersecting_half_shape {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g h u v:V (K:=K) n)(hg:Body normal off g)(hh:Body normal off h)
 (hu:Shape normal off g u)(hv:Shape normal off h v)
 (hx:add g (scale (2:K)⁻¹ u)=add h (scale (2:K)⁻¹ v)):
 (∀a,height (normal a) (off a) g≤3*height (normal a) (off a) h∧height (normal a) (off a) h≤3*height (normal a) (off a) g)∧
 Outlined normal off h 2 g:=by
 have htwo:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hi:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hr:∀a,height (normal a) (off a) g≤3*height (normal a) (off a) h∧height (normal a) (off a) h≤3*height (normal a) (off a) g:=by
   intro a
   have he:=congrArg (height (normal a) (off a)) hx
   rw[height_add_scale,height_add_scale] at he
   have hu1:=hu a
   have hv1:=hv a
   have h1:=OrderedRing.mul_le_mul_of_nonneg_left hu1.1 hi
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hu1.2 hi
   have h3:=OrderedRing.mul_le_mul_of_nonneg_left hv1.1 hi
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left hv1.2 hi
   have e1:2*(height (normal a) (off a) g+(2:K)⁻¹*dot (normal a) u)=2*(height (normal a) (off a) h+(2:K)⁻¹*dot (normal a) v):=by rw[he]
   grind
 refine ⟨hr,?_⟩
 intro a
 have hh1:=hg a;have hh2:=hh a;have hr1:=hr a
 rw[height_sub (normal a) g h (off a)];grind
theorem shape_transfer_third {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g h v:V (K:=K) n)(hr:∀a,height (normal a) (off a) h≤3*height (normal a) (off a) g)
 (hv:Shape normal off h v):Shape normal off g (scale (3:K)⁻¹ v):=by
 intro a
 rw[dot_scale]
 have hh:=hv a
 have hh3:=hr a
 have hi:0≤(3:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have he:(3:K)*(3:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hh.1 hi
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hh.2 hi
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left hh3 hi
 grind
theorem cap_cover_outline {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g h y:V (K:=K) n)(d:K)(hd:0≤d)
 (hr:∀a,height (normal a) (off a) g≤3*height (normal a) (off a) h)
 (hgh:Outlined normal off h 2 g)(hy:Outlined normal off g d y):
 Outlined normal off h (3*d+2) y:=by
 intro a
 have h1:=hgh a;have h2:=hy a
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left (hr a) hd
 have he:dot (normal a) (sub y h)=dot (normal a) (sub y g)+dot (normal a) (sub g h):=by rw[dot_sub,dot_sub,dot_sub];grind
 rw[he]
 grind
theorem cap_cover_height {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (a:A)(h y:V (K:=K) n)(r c:K)(hr:0≤r)(hc:height (normal a) (off a) h≤c)
 (hy:Outlined normal off h r y):
 height (normal a) (off a) y≤(1+r)*c:=by
 have hh:=(hy a).2
 rw[height_sub (normal a) y h (off a)] at hh
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left hc hr
 grind
theorem test_body_halfshift {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g p v:V (K:=K) n)(hp:Shape normal off g p)(hv:Shape normal off g v)
 (a:A)(hmax:dot (normal a) v≤dot (normal a) p)(c:K)(hc:height (normal a) (off a) g≤c):
 Body normal off (add (sub g (scale (2:K)⁻¹ p)) (scale (2:K)⁻¹ v))∧
 height (normal a) (off a) (add (sub g (scale (2:K)⁻¹ p)) (scale (2:K)⁻¹ v))≤c:=by
 have htwo:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hpos:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hhalf:(2:K)⁻¹≤1:=by grind
 have h1:Body normal off (sub g p):=(shape_actual_symmetry normal off g p).1 hp |>.2
 have h2:Body normal off (add g v):=(shape_actual_symmetry normal off g v).1 hv |>.1
 have hmix:=body_convex normal off (sub g p) (add g v) (2:K)⁻¹ hpos hhalf h1 h2
 have he:mix (2:K)⁻¹ (sub g p) (add g v)=add (sub g (scale (2:K)⁻¹ p)) (scale (2:K)⁻¹ v):=by
   funext i;unfold mix sub add scale;grind
 rw[he] at hmix
 refine ⟨hmix,?_⟩
 rw[height_add_scale]
 unfold height
 rw[dot_sub,dot_scale]
 have hh:=OrderedRing.mul_le_mul_of_nonneg_left hmax hpos
 unfold height at hc
 grind
theorem test_body_center_bound {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g h p:V (K:=K) n)(hp:Shape normal off g p)(hh:Body normal off h)
 (hr:∀a,height (normal a) (off a) g≤3*height (normal a) (off a) h)(hgh:Outlined normal off h 2 g):
 Outlined normal off h 4 (sub g (scale (2:K)⁻¹ p)):=by
 intro a
 have h1:=hgh a
 have h2:=hp a
 have h3:=hr a
 have h4:=hh a
 have hi:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have he:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left h2.1 hi
 have h6:=OrderedRing.mul_le_mul_of_nonneg_left h2.2 hi
 have h7:=OrderedRing.mul_le_mul_of_nonneg_left h3 hi
 have hd:dot (normal a) (sub (sub g (scale (2:K)⁻¹ p)) h)=dot (normal a) (sub g h)-(2:K)⁻¹*dot (normal a) p:=by rw[dot_sub,dot_sub,dot_scale,dot_sub];grind
 rw[hd];grind
theorem shape_convex {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)(g:V (K:=K) n):
 Convex (Shape normal off g):=by
 intro x y θ hθ hθ' hx hy a
 rw[dot_mix]
 have h1:=hx a;have h2:=hy a
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1.1 hθ
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2.1 (show 0≤1-θ by grind)
 have h5:=OrderedRing.mul_le_mul_of_nonneg_left h1.2 hθ
 have h6:=OrderedRing.mul_le_mul_of_nonneg_left h2.2 (show 0≤1-θ by grind)
 grind
theorem test_body_sixth {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g h p v:V (K:=K) n)(hp:Shape normal off g p)(hv:Shape normal off h v)
 (hr:∀a,height (normal a) (off a) h≤3*height (normal a) (off a) g)
 (a:A)(hmax:∀q,Shape normal off g q→dot (normal a) q≤dot (normal a) p)
 (c:K)(hc:height (normal a) (off a) g≤c):
 Body normal off (add (sub g (scale (2:K)⁻¹ p)) (scale (6:K)⁻¹ v))∧
 height (normal a) (off a) (add (sub g (scale (2:K)⁻¹ p)) (scale (6:K)⁻¹ v))≤c:=by
 have hthird:=shape_transfer_third normal off g h v hr hv
 have htest:=test_body_halfshift normal off g p (scale (3:K)⁻¹ v) hp hthird a (hmax _ hthird) c hc
 have he:scale (2:K)⁻¹ (scale (3:K)⁻¹ v)=scale (6:K)⁻¹ v:=by
   funext i;unfold scale
   have h2:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h3:(3:K)*(3:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h6:(6:K)*(6:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 rwa[he] at htest
theorem test_grid_twelfth {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g h p q z v:V (K:=K) n)(hp:Shape normal off g p)(hq:Shape normal off h q)(hv:Shape normal off h v)
 (hr:∀a,height (normal a) (off a) h≤3*height (normal a) (off a) g)
 (hz:z=add (sub g (scale (2:K)⁻¹ p)) (scale (12:K)⁻¹ q))
 (a:A)(hmax:∀q,Shape normal off g q→dot (normal a) q≤dot (normal a) p)
 (c:K)(hc:height (normal a) (off a) g≤c):
 Body normal off (add z (scale (12:K)⁻¹ v))∧height (normal a) (off a) (add z (scale (12:K)⁻¹ v))≤c:=by
 have htwo:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hpos:0≤(2:K)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hhalf:(2:K)⁻¹≤1:=by grind
 have hm:=shape_convex normal off h q v (2:K)⁻¹ hpos hhalf hq hv
 have htest:=test_body_sixth normal off g h p (mix (2:K)⁻¹ q v) hp hm hr a hmax c hc
 have he:add z (scale (12:K)⁻¹ v)=add (sub g (scale (2:K)⁻¹ p)) (scale (6:K)⁻¹ (mix (2:K)⁻¹ q v)):=by
   rw[hz];funext i;unfold add sub scale mix
   have h6:(6:K)*(6:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have h12:(12:K)*(12:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
 rwa[←he] at htest
theorem cap_cover_from_intersection {A:Type}{n:Nat}(normal:A→V (K:=K) n)(off:A→K)
 (g h u v y:V (K:=K) n)(hg:Body normal off g)(hh:Body normal off h)
 (hu:Shape normal off g u)(hv:Shape normal off h v)
 (hx:add g (scale (2:K)⁻¹ u)=add h (scale (2:K)⁻¹ v))
 (d:K)(hd:0≤d)(hy:Outlined normal off g d y)
 (a:A)(c:K)(hc:height (normal a) (off a) h≤c):
 height (normal a) (off a) y≤(3*d+3)*c:=by
 have hinter:=intersecting_half_shape normal off g h u v hg hh hu hv hx
 have h2:=cap_cover_outline normal off g h y d hd (fun a=>(hinter.1 a).1) hinter.2 hy
 have hh:=cap_cover_height normal off a h y (3*d+2) c (by grind) hc h2
 grind
end R141CapNet
#print axioms R141CapNet.height_add_scale
#print axioms R141CapNet.height_sub
#print axioms R141CapNet.body_convex
#print axioms R141CapNet.shape_actual_symmetry
#print axioms R141CapNet.intersecting_half_shape
#print axioms R141CapNet.shape_transfer_third
#print axioms R141CapNet.cap_cover_outline
#print axioms R141CapNet.cap_cover_height
#print axioms R141CapNet.test_body_halfshift
#print axioms R141CapNet.test_body_center_bound
#print axioms R141CapNet.shape_convex
#print axioms R141CapNet.test_body_sixth
#print axioms R141CapNet.test_grid_twelfth
#print axioms R141CapNet.cap_cover_from_intersection
