import Std
set_option warningAsError true
namespace R188JunctionHeights
/-- Four times the nonconstant tile odometer for a curvature-one square.
    X,Y are doubled offsets from its centre; S,T are doubled slopes. -/
def tile4 (l S T X Y:Int):Int:=S*X+T*Y-l*X*Y
/-- Original short diagonal junction: slope on the opposite square is
    s - i a1, i.e. doubled slopes S+2l,T-2l+2. The four physical neighbours
    of the common vertex lie in these two opposite unit squares. -/
theorem short_diagonal_height (l S T:Int) :
    (tile4 l S T (-1) (-1)-tile4 l S T 1 (-1))+
    (tile4 l S T 1 1-tile4 l S T 1 (-1))+
    (tile4 l (S+2*l) (T-2*l+2) 1 1-tile4 l (S+2*l) (T-2*l+2) (-1) 1)+
    (tile4 l (S+2*l) (T-2*l+2) (-1) (-1)-tile4 l (S+2*l) (T-2*l+2) (-1) 1) = -4 := by
  unfold tile4; grind
/-- Exact integrality of the unit-square height differences when S,T each
    have the same parity as l. The additive constant is immaterial. -/
theorem unit_square_admissible (l s t:Int) :
    ∃ a b c:Int,
      tile4 l (l+2*s) (l+2*t) 1 (-1)-tile4 l (l+2*s) (l+2*t) (-1) (-1)=4*a ∧
      tile4 l (l+2*s) (l+2*t) (-1) 1-tile4 l (l+2*s) (l+2*t) (-1) (-1)=4*b ∧
      tile4 l (l+2*s) (l+2*t) 1 1-tile4 l (l+2*s) (l+2*t) (-1) (-1)=4*c := by
  refine ⟨l+s,l+t,l+s+t,?_⟩
  unfold tile4;omega
/-- The slope compatibility arithmetic at the curvature-one parent/child
    SU contact; the shift is (-1/2, l+1/2), hence parity toggles. -/
theorem unit_slope_toggle (l s t:Int):
    ∃ s' t':Int, l+2*s-1=(l+1)+2*s' ∧ l+2*t+2*l+1=(l+1)+2*t' := by
  exact ⟨s-1,t+l,by omega,by omega⟩
/-- In the rotated periodic tiling, total Laplacian sum -1 rather than +1,
    all common contributions identical and two reflected triple heights equal,
    forces the exceptional triple height to be zero. -/
theorem reflected_triple_height (common d:Int) (hOld:common+2=1) (hNew:common+2*d=-1):d=0 := by omega
/-- At a Ford line junction, one corner class replaces the ordinary value 1;
    total periodic sum 0 rather than 1 forces that corner height to be zero. -/
theorem line_corner_height (common d:Int) (hOld:common+1=1) (hNew:common+d=0):d=0 := by omega
def horizontal (l S T y:Int):Int:=tile4 l S T 1 y-tile4 l S T (-1) y
def vertical (l S T x:Int):Int:=tile4 l S T x 1-tile4 l S T x (-1)

/-- Every positive-area common edge in the curvature-one LL relations.
    The v1 relation is diagonal, with only a common point. -/
theorem unit_LL_edges (l S T:Int):
    vertical l S T 1=vertical l (S+2) (T-2*l) (-1) ∧
    horizontal l S T 1=horizontal l (S-2*l) T (-1) := by
  unfold vertical horizontal tile4;constructor <;> grind
/-- The two actual positive-area common edges in the curvature-one RR
    relations; negative translations are obtained by exchanging the pair. -/
theorem unit_RR_edges (l S T:Int):
    horizontal l S T 1=horizontal l (S-2*l) (T-2) (-1) ∧
    vertical l S T (-1)=vertical l S (T+2*l) 1 := by
  unfold vertical horizontal tile4;constructor <;> grind
/-- All four orientations of the curvature-one subtile adjacency, not just
    the single example printed in the original proof. -/
theorem unit_SU_edges (l S T:Int):
    horizontal l S T (-1)=horizontal (l-1) (S+2*l-1) (T+1) 1 ∧
    vertical l S T 1=vertical (l-1) (S+1) (T-2*l+1) (-1) ∧
    horizontal l S T 1=horizontal (l-1) (S-2*l+1) (T-1) (-1) ∧
    vertical l S T (-1)=vertical (l-1) (S-1) (T+2*l-1) 1 := by
  unfold vertical horizontal tile4;repeat' constructor <;> grind
#print axioms unit_LL_edges
#print axioms unit_RR_edges
#print axioms unit_SU_edges
#print axioms short_diagonal_height
#print axioms unit_square_admissible
#print axioms unit_slope_toggle
#print axioms reflected_triple_height
#print axioms line_corner_height
end R188JunctionHeights
