import HexagonalLatticeAlgebra
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace R187DescartesChain
open HexagonalLatticeAlgebra
/-- Bilinear Gaussian pairing that recovers the star-certified circle coordinates. -/
def bil (u v a b:G)(M:M):G:=add (mul u (mv M a b).1) (mul v (mv M a b).2)
theorem gadd_eq (a b:G):a+b=add a b:=rfl
theorem gmul_eq (a b:G):a*b=mul a b:=rfl

theorem pairing_transform (u v a b:G)(m:M) :
  bil (mv (mc m) u v).1 (mv (mc m) u v).2 (mv m a b).1 (mv m a b).2 Ω =
  bil u v a b (K m) := by
  rcases u with ⟨ur,ui⟩;rcases v with ⟨vr,vi⟩;rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩
  rcases m with ⟨⟨m1,m2⟩,⟨m3,m4⟩,⟨m5,m6⟩,⟨m7,m8⟩⟩
  simp [bil,mv,mc,K,mm,adj,Ω,real,gadd_eq,gmul_eq,add,mul,conj]
  constructor <;> grind

theorem center_pairing (a b c d:G)(m:M) :
    (moveCoords m a b c d).2 = mul (neg I) (bil c d a b (K m)) := by
  have h:=pairing_transform c d a b m
  rw [←h]
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩
  rcases m with ⟨⟨m1,m2⟩,⟨m3,m4⟩,⟨m5,m6⟩,⟨m7,m8⟩⟩
  simp [moveCoords,coords,center,bil,mv,mc,Ω,I,real,add,mul,sub,neg,conj]
  constructor <;> grind

theorem curvature_pairing (a b c d:G)(m:M) :
    bil (conj a) (conj b) a b (K m) = ⟨0,2*(moveCoords m a b c d).1.re⟩ := by
  rw [←pairing_transform (conj a) (conj b) a b m]
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩
  rcases m with ⟨⟨m1,m2⟩,⟨m3,m4⟩,⟨m5,m6⟩,⟨m7,m8⟩⟩
  simp [moveCoords,coords,curvature,bil,mv,mc,Ω,real,add,mul,conj]
  constructor <;> grind

/-- Linearity of the bilinear evaluation in the matrix. -/
theorem pairing_add (u v a b:G)(m n:M):bil u v a b (ma m n)=add (bil u v a b m) (bil u v a b n) := by
  rcases u with ⟨ur,ui⟩;rcases v with ⟨vr,vi⟩;rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩
  rcases m with ⟨⟨m1,m2⟩,⟨m3,m4⟩,⟨m5,m6⟩,⟨m7,m8⟩⟩
  rcases n with ⟨⟨n1,n2⟩,⟨n3,n4⟩,⟨n5,n6⟩,⟨n7,n8⟩⟩
  simp [bil,ma,mv,gadd_eq,add,mul]
  constructor <;> grind

theorem coords_same_K (a b c d:G)(m n:M)(h:K m=K n):moveCoords m a b c d=moveCoords n a b c d := by
  have h1:=curvature_pairing a b c d m
  have h2:=curvature_pairing a b c d n
  rw [h] at h1
  have hh:=h1.symm.trans h2
  have hc:=congrArg G.im hh
  have hreal:(moveCoords m a b c d).1.re=(moveCoords n a b c d).1.re:=by simp at hc;omega
  apply Prod.ext
  · unfold moveCoords coords at *
    simpa [real] using hreal
  · rw [center_pairing,center_pairing,h]

def pairAdd (p q:G×G):G×G:=(add p.1 q.1,add p.2 q.2)
def two (p:G×G):G×G:=pairAdd p p

theorem descartes_x (a b c d:G):pairAdd (moveCoords mx a b c d) (moveCoords nx a b c d)=two (pairAdd (pairAdd (coords a b c d) (moveCoords ny a b c d)) (moveCoords nz a b c d)):=by
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩
  simp [pairAdd,two,moveCoords,coords,curvature,center,mv,mc,mx,nx,ny,nz,real,add,mul,neg,sub,conj,I]
  constructor <;> (try constructor) <;> grind

theorem descartes_y (a b c d:G):pairAdd (moveCoords my a b c d) (moveCoords ny a b c d)=two (pairAdd (pairAdd (coords a b c d) (moveCoords nx a b c d)) (moveCoords nz a b c d)):=by
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩
  simp [pairAdd,two,moveCoords,coords,curvature,center,mv,mc,my,nx,ny,nz,real,add,mul,neg,sub,conj,I]
  constructor <;> (try constructor) <;> grind

theorem descartes_z (a b c d:G):pairAdd (moveCoords mz a b c d) (moveCoords nz a b c d)=two (pairAdd (pairAdd (coords a b c d) (moveCoords nx a b c d)) (moveCoords ny a b c d)):=by
  rcases a with ⟨ar,ai⟩;rcases b with ⟨br,bi⟩;rcases c with ⟨cr,ci⟩;rcases d with ⟨dr,di⟩
  simp [pairAdd,two,moveCoords,coords,curvature,center,mv,mc,mz,nx,ny,nz,real,add,mul,neg,sub,conj,I]
  constructor <;> (try constructor) <;> grind

theorem parent_coords_preserved (a b c d:G):
  moveCoords (mm ny mx) a b c d=moveCoords ny a b c d ∧
  moveCoords (mm nz mx) a b c d=moveCoords nz a b c d ∧
  moveCoords (mm nx my) a b c d=moveCoords nx a b c d ∧
  moveCoords (mm nz my) a b c d=moveCoords nz a b c d ∧
  moveCoords (mm nx mz) a b c d=moveCoords nx a b c d ∧
  moveCoords (mm ny mz) a b c d=moveCoords ny a b c d :=
  ⟨coords_same_K _ _ _ _ _ _ K_step.1,
   coords_same_K _ _ _ _ _ _ K_step.2.1,
   coords_same_K _ _ _ _ _ _ K_step.2.2.1,
   coords_same_K _ _ _ _ _ _ K_step.2.2.2.1,
   coords_same_K _ _ _ _ _ _ K_step.2.2.2.2.1,
   coords_same_K _ _ _ _ _ _ K_step.2.2.2.2.2⟩
#print axioms coords_same_K
#print axioms descartes_x
#print axioms descartes_y
#print axioms descartes_z
#print axioms parent_coords_preserved
#print axioms pairing_transform
#print axioms center_pairing
#print axioms curvature_pairing
#print axioms pairing_add
end R187DescartesChain
