import Std
namespace HexagonalLatticeAlgebra
structure G where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def add (a b : G) : G := ⟨a.re+b.re,a.im+b.im⟩
def neg (a : G) : G := ⟨-a.re,-a.im⟩
def sub (a b : G) : G := add a (neg b)
def mul (a b : G) : G := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def conj (a : G) : G := ⟨a.re,-a.im⟩
def real (a : Int) : G := ⟨a,0⟩
def I : G := ⟨0,1⟩
instance : Add G := ⟨add⟩
instance : Neg G := ⟨neg⟩
instance : Sub G := ⟨sub⟩
instance : Mul G := ⟨mul⟩
structure M where
  a : G
  b : G
  c : G
  d : G
  deriving DecidableEq, Repr

def mm (x y:M) : M := ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def ma (x y:M) : M := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def adj (x:M) : M := ⟨conj x.a,conj x.c,conj x.b,conj x.d⟩
def mc (x:M) : M := ⟨conj x.a,conj x.b,conj x.c,conj x.d⟩
def det (x:M) : G := x.a*x.d-x.b*x.c

def one : M := ⟨real 1,real 0,real 0,real 1⟩
def mx : M := ⟨⟨0,-1⟩,⟨0,-2⟩,⟨1,0⟩,⟨2,1⟩⟩
def my : M := ⟨⟨1,1⟩,⟨-1,0⟩,⟨-1,0⟩,⟨1,-1⟩⟩
def mz : M := ⟨⟨2,-1⟩,⟨1,0⟩,⟨0,2⟩,⟨0,1⟩⟩
def nx : M := ⟨⟨2,1⟩,⟨0,2⟩,⟨-1,0⟩,⟨0,-1⟩⟩
def ny : M := ⟨⟨1,-1⟩,⟨1,0⟩,⟨1,0⟩,⟨1,1⟩⟩
def nz : M := ⟨⟨0,1⟩,⟨-1,0⟩,⟨0,-2⟩,⟨2,-1⟩⟩
def Ω : M := ⟨real 0,real 1,real (-1),real 0⟩
def K (x:M) : M := mm (mm (adj x) Ω) x

theorem inverses : mm mx nx = one ∧ mm my ny = one ∧ mm mz nz = one := by decide
theorem determinant_one : det mx = real 1 ∧ det my = real 1 ∧ det mz = real 1 := by decide
theorem K_step : K (mm ny mx) = K ny ∧ K (mm nz mx) = K nz ∧ K (mm nx my) = K nx ∧ K (mm nz my) = K nz ∧ K (mm nx mz) = K nx ∧ K (mm ny mz) = K ny := by decide
theorem K_descartes : ma (K mx) (K nx) = ma (ma (ma Ω (K ny)) (K nz)) (ma (ma Ω (K ny)) (K nz)) ∧ ma (K my) (K ny) = ma (ma (ma Ω (K nx)) (K nz)) (ma (ma Ω (K nx)) (K nz)) ∧ ma (K mz) (K nz) = ma (ma (ma Ω (K nx)) (K ny)) (ma (ma Ω (K nx)) (K ny)) := by decide

def mv (m : M) (x y : G) : G × G := (add (mul m.a x) (mul m.b y),add (mul m.c x) (mul m.d y))
def displacements (ξ ζ υ : G) : G × G := (add (add (add ξ ζ) υ) (mul I ξ), add (add (sub (neg ξ) ζ) (mul I ζ)) (mul I υ))

theorem displacement_x (ξ ζ υ : G) : displacements (sub (add ξ ζ) (mul I υ)) ζ υ = mv mx (displacements ξ ζ υ).1 (displacements ξ ζ υ).2 := by
  rcases ξ with ⟨a,b⟩; rcases ζ with ⟨c,d⟩; rcases υ with ⟨e,f⟩
  simp [displacements,mv,mx,I,add,sub,mul,neg]
  constructor <;> constructor <;> omega

theorem displacement_y (ξ ζ υ : G) : displacements ξ ζ (add (add υ (mul I ξ)) ζ) = mv my (displacements ξ ζ υ).1 (displacements ξ ζ υ).2 := by
  rcases ξ with ⟨a,b⟩; rcases ζ with ⟨c,d⟩; rcases υ with ⟨e,f⟩
  simp [displacements,mv,my,I,add,sub,mul,neg]
  constructor <;> constructor <;> omega

theorem displacement_z (ξ ζ υ : G) : displacements ξ (add (add ζ υ) ξ) υ = mv mz (displacements ξ ζ υ).1 (displacements ξ ζ υ).2 := by
  rcases ξ with ⟨a,b⟩; rcases ζ with ⟨c,d⟩; rcases υ with ⟨e,f⟩
  simp [displacements,mv,mz,I,add,sub,mul,neg]
  constructor <;> constructor <;> omega
def star (m1 m2 u1 u2:G) : G := sub (mul u2 (conj m1)) (mul u1 (conj m2))
def moveStar (m:M) (a b c d:G) : G := star (mv m a b).1 (mv m a b).2 (mv (mc m) c d).1 (mv (mc m) c d).2

theorem star_x (a b c d : G) : moveStar mx a b c d = star a b c d := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩; rcases c with ⟨c,c'⟩; rcases d with ⟨d,d'⟩
  simp [moveStar,star,mv,mx,mc,add,sub,mul,neg,conj]
  constructor <;> grind

theorem star_y (a b c d : G) : moveStar my a b c d = star a b c d := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩; rcases c with ⟨c,c'⟩; rcases d with ⟨d,d'⟩
  simp [moveStar,star,mv,my,mc,add,sub,mul,neg,conj]
  constructor <;> grind

theorem star_z (a b c d : G) : moveStar mz a b c d = star a b c d := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩; rcases c with ⟨c,c'⟩; rcases d with ⟨d,d'⟩
  simp [moveStar,star,mv,mz,mc,add,sub,mul,neg,conj]
  constructor <;> grind
def curvature (a b:G) : Int := (mul (conj a) b).im
def center (a b c d:G) : G := mul (neg I) (sub (mul c b) (mul d a))
def coords (a b c d:G) : G × G := (real (curvature a b),center a b c d)
def moveCoords (m:M) (a b c d:G) : G × G := coords (mv m a b).1 (mv m a b).2 (mv (mc m) c d).1 (mv (mc m) c d).2

theorem circle_equation1 (a b c d:G) : sub (add a (mul (center a b c d) (conj a))) (mul (real (2*curvature a b)) c) = mul (mul I a) (sub (star a b c d) I) := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩; rcases c with ⟨c,c'⟩; rcases d with ⟨d,d'⟩
  simp [center,curvature,star,add,sub,mul,neg,conj,I,real]
  constructor <;> grind

theorem circle_equation2 (a b c d:G) : sub (add b (mul (center a b c d) (conj b))) (mul (real (2*curvature a b)) d) = mul (mul I b) (sub (star a b c d) I) := by
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩; rcases c with ⟨c,c'⟩; rcases d with ⟨d,d'⟩
  simp [center,curvature,star,add,sub,mul,neg,conj,I,real]
  constructor <;> grind

-- Base circle and its three parent lines/circles, checked exactly.
def ba : G := ⟨2,1⟩
def bb : G := ⟨-2,1⟩
def bc : G := ⟨1,1⟩
def bd : G := ⟨0,-1⟩
theorem base_star : star ba bb bc bd = I := by decide
theorem base_coords : coords ba bb bc bd = (real 4, ⟨1,4⟩) ∧ moveCoords ny ba bb bc bd = (real 0,real (-1)) ∧ moveCoords nx ba bb bc bd = (real 1,⟨1,2⟩) ∧ moveCoords nz ba bb bc bd = (real 1,real 1) := by decide
def smul (k:Int) (a:G) : G := ⟨k*a.re,k*a.im⟩
def integral (k:Int) (q x:G) : Prop := ∃ u:G, add x (mul q (conj x)) = smul (2*k) u

theorem integral_det (k:Int) (q a x:G) (ha:integral k q a) (hx:integral k q x) : ∃ j:Int, curvature a x = k*j := by
  rcases ha with ⟨u,hu⟩; rcases hx with ⟨v,hv⟩
  refine ⟨(sub (mul v (conj a)) (mul u (conj x))).im, ?_⟩
  have H : sub (mul (add x (mul q (conj x))) (conj a)) (mul (add a (mul q (conj a))) (conj x)) = ⟨0,2*curvature a x⟩ := by
    rcases a with ⟨ar,ai⟩; rcases x with ⟨xr,xi⟩; rcases q with ⟨qr,qi⟩
    simp [curvature,add,sub,mul,neg,conj]
    constructor <;> grind
  rw [hu,hv] at H
  have HH := congrArg G.im H
  rcases a with ⟨ar,ai⟩; rcases x with ⟨xr,xi⟩; rcases u with ⟨ur,ui⟩; rcases v with ⟨vr,vi⟩
  simp [smul,curvature,add,sub,mul,neg,conj] at HH ⊢
  grind

theorem linear_form (k l:Int) (a b x:G) (hc:curvature a b ≠ 0) (hx:curvature x b = curvature a b*k) (hy:curvature a x = curvature a b*l) : x=add (smul k a) (smul l b) := by
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases x with ⟨xr,xi⟩
  simp [curvature,mul,conj,add,smul] at hc hx hy ⊢
  constructor
  · apply Int.eq_of_mul_eq_mul_left hc
    calc
      (ar * bi + -ai * br) * xr = ar * (xr * bi + -xi * br) + br * (ar * xi + -ai * xr) := by grind
      _ = ar * ((ar * bi + -ai * br) * k) + br * ((ar * bi + -ai * br) * l) := by rw [hx,hy]
      _ = (ar * bi + -ai * br) * (k * ar + l * br) := by grind
  · apply Int.eq_of_mul_eq_mul_left hc
    calc
      (ar * bi + -ai * br) * xi = ai * (xr * bi + -xi * br) + bi * (ar * xi + -ai * xr) := by grind
      _ = ai * ((ar * bi + -ai * br) * k) + bi * ((ar * bi + -ai * br) * l) := by rw [hx,hy]
      _ = (ar * bi + -ai * br) * (k * ai + l * bi) := by grind

theorem lattice_exact (k:Int) (q a b:G) (hc:curvature a b=k) (hn:k≠0) (ha:integral k q a) (hb:integral k q b) (x:G) : integral k q x ↔ ∃ i j:Int, x=add (smul i a) (smul j b) := by
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := integral_det k q a x ha hx
    obtain ⟨i,hi⟩ := integral_det k q x b hx hb
    refine ⟨i,j,linear_form i j a b x ?_ ?_ ?_⟩
    · simpa [hc] using hn
    · simpa [hc] using hi
    · simpa [hc] using hj
  · rintro ⟨i,j,rfl⟩
    rcases ha with ⟨u,hu⟩;rcases hb with ⟨v,hv⟩
    refine ⟨add (smul i u) (smul j v),?_⟩
    have H : add (smul i (add a (mul q (conj a)))) (smul j (add b (mul q (conj b)))) = add (add (smul i a) (smul j b)) (mul q (conj (add (smul i a) (smul j b)))) := by
      rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases q with ⟨qr,qi⟩
      simp [smul,add,mul,conj]
      constructor <;> grind
    rw [hu,hv] at H
    rw [← H]
    rcases u with ⟨ur,ui⟩;rcases v with ⟨vr,vi⟩
    simp [smul,add]
    constructor <;> grind
theorem integral_a_of_star (a b c d:G) (H:star a b c d=I) : integral (curvature a b) (center a b c d) a := by
  refine ⟨c,?_⟩
  have h := circle_equation1 a b c d
  rw [H] at h
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩
  simp [center,curvature,add,sub,mul,neg,conj,I,real,smul] at h ⊢
  constructor <;> grind

theorem integral_b_of_star (a b c d:G) (H:star a b c d=I) : integral (curvature a b) (center a b c d) b := by
  refine ⟨d,?_⟩
  have h := circle_equation2 a b c d
  rw [H] at h
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩
  simp [center,curvature,add,sub,mul,neg,conj,I,real,smul] at h ⊢
  constructor <;> grind

theorem circle_lattice_exact (a b c d:G) (H:star a b c d=I) (hn:curvature a b≠0) (x:G) : integral (curvature a b) (center a b c d) x ↔ ∃ i j:Int, x=add (smul i a) (smul j b) :=
  lattice_exact (curvature a b) (center a b c d) a b rfl hn (integral_a_of_star a b c d H) (integral_b_of_star a b c d H) x
#print axioms integral_a_of_star
#print axioms integral_b_of_star
#print axioms circle_lattice_exact
#print axioms integral_det
#print axioms linear_form
#print axioms lattice_exact
#print axioms circle_equation1
#print axioms circle_equation2
#print axioms base_star
#print axioms base_coords
#print axioms star_x
#print axioms star_y
#print axioms star_z
#print axioms inverses
#print axioms determinant_one
#print axioms K_step
#print axioms K_descartes
#print axioms displacement_x
#print axioms displacement_y
#print axioms displacement_z
end HexagonalLatticeAlgebra
