import HexagonalLatticeAlgebra
set_option warningAsError true
namespace R187TorusAndRigidity
open HexagonalLatticeAlgebra
/-- Euler count for a one-face torus graph after valence-two suppression. -/
theorem torus_degree_case (v3 v4 e:Nat)(hE:e=v3+v4+1)(hD:2*e=3*v3+4*v4) :
    (v3=2 ∧ v4=0 ∧ e=3) ∨ (v3=0 ∧ v4=1 ∧ e=2) := by omega

abbrev P := Int×Int
def padd (a b:P):P:=(a.1+b.1,a.2+b.2)
def steps : List P := [(1,0),(-1,0),(0,1),(0,-1)]
def adj (p q:P):Prop:=∃ s∈steps,q=padd p s
/-- Two neighbouring tiles at a fourfold corner are physically distinct and
    the remaining tile belongs to both adjacency sets. This uniquely gives
    the diagonal neighbour in the independent edge-shift basis. -/
theorem fourfold_diagonal (p:P)(h1:adj (1,0) p)(h2:adj (0,1) p)(h0:p≠(0,0)):p=(1,1) := by
  obtain ⟨a,ha,he⟩:=h1;obtain ⟨b,hb,hf⟩:=h2
  simp [steps] at ha hb
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;> subst a <;> subst b <;> simp [padd] at he hf <;> grind
/-- All four edge neighbours and all four diagonal corner neighbours of
    a rank-two rectangular torus presentation are distinct. -/
theorem fourfold_eight_distinct : (steps++[(1,1),(1,-1),(-1,1),(-1,-1)]).Nodup := by decide

/-- The star identity gives an explicit Gaussian integer unit combination,
    establishing L+iL=Z[i] with no index estimate. -/
theorem unit_ideal_of_star (a b c d:G)(H:star a b c d=I):
    add (mul (mul I (conj d)) a) (mul (neg (mul I (conj c))) b)=real 1 := by
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩
  have HR:=congrArg G.re H;have HI:=congrArg G.im H
  simp [star,add,mul,neg,conj,sub,I,real] at HR HI ⊢
  constructor <;> grind
/-- Two centre numerators of same curvature whose lattices contain the same
    star-certified generator pair coincide modulo 2c Z[i]. -/
theorem center_rigidity (k:Int)(q q' a b c d:G)(H:star a b c d=I)
   (ha:integral k q a)(hb:integral k q b)(ha':integral k q' a)(hb':integral k q' b):
    ∃ w:G, sub q' q=smul (2*k) w := by
  obtain ⟨u,hu⟩:=ha;obtain ⟨v,hv⟩:=hb;obtain ⟨u',hu'⟩:=ha';obtain ⟨v',hv'⟩:=hb'
  have haD : mul (sub q' q) (conj a) = smul (2*k) (sub u' u) := by
    rcases a with ⟨ar,ai⟩;rcases q with ⟨qr,qi⟩;rcases q' with ⟨rr,ri⟩;rcases u with ⟨ur,ui⟩;rcases u' with ⟨vr,vi⟩
    have h1:=congrArg G.re hu;have h2:=congrArg G.im hu;have h3:=congrArg G.re hu';have h4:=congrArg G.im hu'
    simp [add,mul,conj,smul,sub,neg] at h1 h2 h3 h4 ⊢
    constructor <;> grind
  have hbD : mul (sub q' q) (conj b) = smul (2*k) (sub v' v) := by
    rcases b with ⟨ar,ai⟩;rcases q with ⟨qr,qi⟩;rcases q' with ⟨rr,ri⟩;rcases v with ⟨ur,ui⟩;rcases v' with ⟨vr,vi⟩
    have h1:=congrArg G.re hv;have h2:=congrArg G.im hv;have h3:=congrArg G.re hv';have h4:=congrArg G.im hv'
    simp [add,mul,conj,smul,sub,neg] at h1 h2 h3 h4 ⊢
    constructor <;> grind
  refine ⟨mul (neg I) (sub (mul d (sub u' u)) (mul c (sub v' v))),?_⟩
  have hComb:sub (mul d (mul (sub q' q) (conj a))) (mul c (mul (sub q' q) (conj b)))=mul (sub q' q) (star a b c d):=by
    rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩;rcases q with ⟨qr,qi⟩;rcases q' with ⟨rr,ri⟩
    simp [star,add,mul,neg,conj,sub]
    constructor <;> grind
  rw [H,haD,hbD] at hComb
  have hR:=congrArg G.re hComb;have hI:=congrArg G.im hComb
  rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩;rcases q with ⟨qr,qi⟩;rcases q' with ⟨rr,ri⟩;rcases u with ⟨ur,ui⟩;rcases u' with ⟨tr,ti⟩;rcases v with ⟨vr,vi⟩;rcases v' with ⟨wr,wi⟩
  simp [add,mul,neg,sub,smul,I] at hR hI ⊢
  constructor <;> grind
/-- In fundamental bands, normalized centre numerators cannot differ by
    a nonzero period. Each real coordinate lies strictly between 0 and 2c. -/
theorem band_coordinate_unique (k a b z:Int)(hk:0<k)(ha:0<a)(ha':a<2*k)(hb:0<b)(hb':b<2*k)(h:b-a=2*k*z):a=b := by
  by_cases hz:0<z
  · have hm:=Int.mul_le_mul_of_nonneg_left (by omega:1≤z) (by omega:0≤2*k)
    omega
  · by_cases hneg:z<0
    · have hm:=Int.mul_le_mul_of_nonneg_left (by omega:z≤ -1) (by omega:0≤2*k)
      omega
    · have hz0:z=0:=by omega
      subst z
      simp at h
      omega
#print axioms torus_degree_case
#print axioms fourfold_diagonal
#print axioms fourfold_eight_distinct
#print axioms unit_ideal_of_star
#print axioms center_rigidity
#print axioms band_coordinate_unique
end R187TorusAndRigidity
