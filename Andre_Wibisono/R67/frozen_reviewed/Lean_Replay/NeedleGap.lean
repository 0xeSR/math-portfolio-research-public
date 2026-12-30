import Std
namespace NeedleGap
open Lean.Grind
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
structure Interval (K:Type) where
  lo:K
  hi:K
def inside (I:Interval K)(y:K):Prop:=I.lo≤y∧y≤I.hi
theorem nearest_gap (I:Interval K)(y s sig:K)
    (hs:0<s)(hSig:s≤sig)(hWidth:I.hi-I.lo=s)(hy:inside I y):
    ∃a b, b-a=3*sig/20∧
      (b≤I.lo∨I.hi≤a)∧
      (∀x,a≤x→x≤b→ -(13*sig/20)≤x-y∧x-y≤13*sig/20) :=by
  rcases hy with ⟨yl,yh⟩
  by_cases h:y-I.lo≤s/2
  · refine ⟨I.lo-3*sig/20,I.lo, ?_,?_⟩
    · grind
    · constructor
      · exact Or.inl (by grind)
      · intro x ha hb
        grind
  · refine ⟨I.hi,I.hi+3*sig/20,?_,Or.inr (by grind),?_⟩
    · grind
    · intro x ha hb
      grind
theorem gap_inside (a b y sig:K)(hSig:0<sig)(hGap:3*sig/20≤b-a)(hy:a≤y∧y≤b):
    ∃c d,a≤c∧d≤b∧d-c=3*sig/20∧
      (∀x,c≤x→x≤d→ -3*sig/20≤x-y∧x-y≤3*sig/20):=by
  by_cases h:y+3*sig/20≤b
  · refine ⟨y,y+3*sig/20,hy.1,h,?_ ,?_⟩
    · grind
    · intro x hx hx'
      grind
  · refine ⟨b-3*sig/20,b,by grind,by grind,?_,?_⟩
    · grind
    · intro x hx hx'
      grind
theorem gaussian_density_bound (z C E:K)(hz:-(13/20:K)≤z∧z≤13/20)
    (hNorm:1/3≤C)(hExp:1-z*z/2≤E):
    1/5≤C*E:=by
  have H:=OrderedRing.mul_nonneg (show 0≤13/20-z by grind) (show 0≤13/20+z by grind)
  have hl:3/5≤E:=by grind
  have h1:=OrderedRing.mul_le_mul_of_nonneg_left hl (show 0≤C by grind)
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hNorm (show 0≤(3/5:K) by grind)
  grind
theorem acceptance_from_gap (g hit:K)(hg:3/100≤g)(hTotal:hit+g≤1):hit≤97/100:=by grind
theorem probability_mass_of_gap (length density mass:K)(hl:3/20≤length)(hd:1/5≤density)
    (hIntegral:length*density≤mass):3/100≤mass:=by
  have a:=OrderedRing.mul_le_mul_of_nonneg_left hd (show 0≤length by grind)
  have b:=OrderedRing.mul_le_mul_of_nonneg_right hl (show 0≤(1/5:K) by grind)
  grind
end NeedleGap
#print axioms NeedleGap.nearest_gap
#print axioms NeedleGap.gap_inside
#print axioms NeedleGap.gaussian_density_bound
#print axioms NeedleGap.probability_mass_of_gap
#print axioms NeedleGap.acceptance_from_gap
