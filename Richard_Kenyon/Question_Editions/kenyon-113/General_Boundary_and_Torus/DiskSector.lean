import Std
namespace DiskSector
theorem excess (V B E F I C delta p : Int)
    (hEuler : V + B - E + F = 1)
    (hTriangles : 3*F+B=2*E)
    (hCorners : 2*I+C=F)
    (hBoundary : delta=B-p) :
    2*(I-V)+(C-delta)=p-2 := by omega

theorem block_bound (k : Nat) (hk : 2 ≤ k) : 2*k ≤ 4*(k-1) := by omega

theorem boundary_block_bound (c delta : Nat) (hd : delta ≤ 1) :
    c-1 ≤ c-delta := by omega

theorem sector_count (q I C S : Nat)
    (h : 2*I+C=2*(q-1)) (hs : S ≤ 4*I+C) :
    S+1 ≤ 4*(q-1)+1 := by omega

theorem no_excess_two_extrema (p : Nat)
    (hP : 2 ≤ p) (h : p-2 = 0) : p=2 := by omega

#print axioms excess
#print axioms block_bound
#print axioms boundary_block_bound
#print axioms sector_count
#print axioms no_excess_two_extrema
end DiskSector
