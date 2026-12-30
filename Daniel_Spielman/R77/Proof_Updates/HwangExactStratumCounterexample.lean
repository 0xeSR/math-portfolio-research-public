import Std
namespace R77Hwang
open Lean.Grind
set_option maxHeartbeats 0
set_option maxRecDepth 10000
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast

def phi (a b c d e : K) : K := (a+b+c)*d*e+(a+d+e)*b*c

theorem square_nonneg (x : K) : 0 ≤ x*x := by
  by_cases h : 0≤x
  · exact OrderedRing.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have h0 := OrderedRing.mul_nonneg h' h'
    grind

theorem cross_upper (a b c d e : K)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e)
    (hsum : a+b+c+d+e=3) : phi a b c d e < 27/16 := by
  let x := b+c
  let y := d+e
  let s := x+y
  let p := x*y
  have hx : 0<x := by dsimp [x]; grind
  have hy : 0<y := by dsimp [y]; grind
  have hs : s=3-a := by dsimp [s,x,y]; grind
  have hp : 0≤p := by
    dsimp [p]
    exact OrderedRing.mul_nonneg (Std.le_of_lt hx) (Std.le_of_lt hy)
  have hxy : 4*p≤s*s := by
    have h := square_nonneg (x-y)
    dsimp [p,s]
    grind
  have hbcp : 4*(b*c)≤x*x := by
    have h := square_nonneg (b-c)
    dsimp [x]
    grind
  have hdep : 4*(d*e)≤y*y := by
    have h := square_nonneg (d-e)
    dsimp [y]
    grind
  have hr := OrderedRing.mul_le_mul_of_nonneg_left hdep (show 0≤a+x by grind)
  have hcol := OrderedRing.mul_le_mul_of_nonneg_left hbcp (show 0≤a+y by grind)
  have hbound : 4*phi a b c d e ≤ a*s*s + (s-2*a)*p := by
    dsimp [phi,x,y,s,p] at *
    grind
  by_cases hsmall : a≤1
  · have hpos : 0≤s-2*a := by grind
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left hxy hpos
    have hbound4 := OrderedRing.mul_le_mul_of_nonneg_left hbound (show (0:K)≤4 by grind)
    have hu0 : 16*phi a b c d e ≤ (s+2*a)*s*s := by grind
    have hu : 16*phi a b c d e ≤ (3-a)*(3-a)*(3+a) := by
      rw [hs] at hu0
      grind
    have hsq := OrderedRing.mul_le_mul_of_nonneg_left hsmall (Std.le_of_lt ha)
    have hfac : 0<9+3*a-a*a := by grind
    have hstrict := OrderedRing.mul_pos ha hfac
    grind
  · have ha1 : 1<a := by grind
    have ha3 : a<3 := by grind
    have hn : 0≤2*a-s := by grind
    have hm := OrderedRing.mul_nonneg hn hp
    have hsquare := square_nonneg (a-1)
    have hfactor := OrderedRing.mul_nonneg hsquare (show 0≤4-a by grind)
    have hu : a*s*s≤4 := by
      rw [hs]
      grind
    grind

theorem cross_family (a : K) :
    phi a ((3-a)/4) ((3-a)/4) ((3-a)/4) ((3-a)/4)
      = (3-a)*(3-a)*(3+a)/16 := by
  unfold phi
  grind

-- The strict upper bound is not attained, and every positive point admits
-- a better point with the exact same five-entry support. No topology needed.
theorem exact_stratum_no_maximum (a b c d e : K)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e)
    (hsum : a+b+c+d+e=3) :
    ∃ t : K, 0<t ∧ t<3 ∧ 0<(3-t)/4 ∧
      t+(3-t)/4+(3-t)/4+(3-t)/4+(3-t)/4=3 ∧
      phi a b c d e < phi t ((3-t)/4) ((3-t)/4) ((3-t)/4) ((3-t)/4) := by
  classical
  have hu := cross_upper a b c d e ha hb hc hd he hsum
  let δ := 27/16 - phi a b c d e
  have hδ : 0<δ := by dsimp [δ]; grind
  let t : K := if δ≤1 then δ/2 else 1/2
  have ht : 0<t := by dsimp [t]; split <;> grind
  have ht1 : t≤1 := by dsimp [t]; split <;> grind
  have htδ : t<δ := by dsimp [t]; split <;> grind
  have hs := square_nonneg t
  have hbound : 9+3*t-t*t≤12 := by grind
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hbound (Std.le_of_lt ht)
  have hgap : 27/16-(3-t)*(3-t)*(3+t)/16 < δ := by grind
  refine ⟨t,ht,by grind,by grind,by grind,?_⟩
  rw [cross_family]
  dsimp [δ] at hgap
  grind

#print axioms cross_upper
#print axioms cross_family
#print axioms exact_stratum_no_maximum
end R77Hwang
