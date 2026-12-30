import Std
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace R188Interface
abbrev P := Int × Int
/-- The edge has primitive difference in the actual integral lattice basis. -/
def Primitive (p q:P) : Prop := ∃ a b:Int, a*(q.1-p.1)+b*(q.2-p.2)=1
/-- A segment cannot contain a lattice point strictly between primitive endpoints. -/
theorem primitive_no_interior (p q z:P) (hp:Primitive p q) (r s:Int) (hr:0<r) (hs:0<s)
    (hx:r*p.1+s*q.1=(r+s)*z.1) (hy:r*p.2+s*q.2=(r+s)*z.2) : False := by
  obtain ⟨a,b,h⟩:=hp
  have h1 : (r+s)*(z.1-p.1)=s*(q.1-p.1) := by grind
  have h2 : (r+s)*(z.2-p.2)=s*(q.2-p.2) := by grind
  have he : (r+s)*(a*(z.1-p.1)+b*(z.2-p.2))=s := by
    calc
      _ = a*((r+s)*(z.1-p.1))+b*((r+s)*(z.2-p.2)) := by grind
      _ = a*(s*(q.1-p.1))+b*(s*(q.2-p.2)) := by rw [h1,h2]
      _ = s*(a*(q.1-p.1)+b*(q.2-p.2)) := by grind
      _ = s := by rw [h]; omega
  let k:=a*(z.1-p.1)+b*(z.2-p.2)
  change (r+s)*k=s at he
  by_cases hk:k≤0
  · have hle:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega:0≤r+s) hk
    omega
  · have hk':1≤k:=by omega
    have hle:=Int.mul_le_mul_of_nonneg_left hk' (by omega:0≤r+s)
    omega

/-- The fundamental triangle X=(0,0), Z=(1,0), Y=(1,1) has no fourth lattice vertex. -/
theorem fundamental_triangle_lattice (p:P) (hy:0≤p.2) (hxy:p.2≤p.1) (hx:p.1≤1) :
    p=(0,0) ∨ p=(1,0) ∨ p=(1,1) := by
  rcases p with ⟨x,y⟩
  simp at *
  omega

/-- Strictly crossing the open X-Y diagonal in the normalized triangle;
    this is equivalent to an intersection at a proper interpolation parameter. -/
def CrossXY (p q:P) : Prop := p.2<p.1 ∧ q.1<q.2 ∧
  0<q.2*p.1-p.2*q.1 ∧ q.2*p.1-p.2*q.1<p.1-p.2+q.2-q.1

def CrossXZ (p q:P) : Prop := p.2<0 ∧ 0<q.2 ∧
  0<q.2*p.1-p.2*q.1 ∧ q.2*p.1-p.2*q.1<q.2-p.2

def CrossZY (p q:P) : Prop := 1<p.1 ∧ q.1<1 ∧
  0<q.2*p.1-p.2*q.1+p.2-q.2 ∧ q.2*p.1-p.2*q.1+p.2-q.2<p.1-q.1

/-- Geometric splitting for the recursive contact lemma: a primitive edge crossing XY
    from its left side, other than one starting at Z, crosses an open side XZ or ZY. -/
theorem crossing_split (p q:P) (hprim:Primitive p q) (h:CrossXY p q) (hz:p≠(1,0)) :
    CrossXZ p q ∨ CrossZY p q := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
  simp [CrossXY,CrossXZ,CrossZY] at h ⊢
  obtain ⟨hba,hcd,hN,hU⟩:=h
  let N:=d*a-b*c
  have hN' : N = (d-c)*a+(a-b)*c := by dsimp [N]; grind
  have hN'' : N = (d-c)*b+(a-b)*d := by dsimp [N]; grind
  have hN0:0<N:=by dsimp [N];omega
  have hU0:N<a-b+d-c:=by dsimp [N];omega
  have hDa:0<a-b:=by omega
  have hDc:0<d-c:=by omega
  by_cases hb:b<0
  · have hd:0<d:=by
      by_cases hd:0<d
      · exact hd
      · exfalso
        have h1:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega:0≤d-c) (by omega:b≤0)
        have h2:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega:0≤a-b) (by omega:d≤0)
        dsimp [N] at hN''; omega
    by_cases hlt:N<d-b
    · left; exact ⟨hb,hd,hN,by simpa [N] using hlt⟩
    · have hne:N≠d-b:=by
        intro he
        apply primitive_no_interior (a,b) (c,d) (1,0) hprim d (-b) hd (by omega)
        simp [N] at he
        · grind
        · grind
      have hgt:d-b<N:=by omega
      have hac:c<a:=by omega
      have hc:c<1:=by
        by_cases hc:c<1
        · exact hc
        · exfalso
          have h1:=Int.mul_le_mul_of_nonneg_left (by omega:1≤a) (by omega:0≤d-c)
          have h2:=Int.mul_le_mul_of_nonneg_left (by omega:1≤c) (by omega:0≤a-b)
          simp at h1 h2
          dsimp [N] at hN'; omega
      have ha:1<a:=by
        by_cases ha:1<a
        · exact ha
        · exfalso
          have h1:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega:0≤d) (by omega:a-1≤0)
          have h2:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega:0≤1-c) (by omega:b≤0)
          have he:N-(d-b)=d*(a-1)+(1-c)*b:=by dsimp [N];grind
          omega
      right; exact ⟨ha,hc,by dsimp [N] at hgt;omega,by omega⟩
  · have ha:1<a:=by
      by_cases hh:1<a
      · exact hh
      · exfalso
        have hab:a=1∧b=0:=by omega
        apply hz
        exact Prod.ext hab.1 hab.2
    have hc:c<1:=by
      by_cases hc:c<1
      · exact hc
      · exfalso
        have h1:=Int.mul_le_mul_of_nonneg_left (by omega:1≤a) (by omega:0≤d-c)
        have h2:=Int.mul_le_mul_of_nonneg_left (by omega:1≤c) (by omega:0≤a-b)
        simp at h1 h2
        dsimp [N] at hN'; omega
    have hgt:d-b<N:=by
      by_cases hd:d≤0
      · omega
      · have h1:=Int.mul_pos (by omega:0<d) (by omega:0<a-1)
        have h2:=Int.mul_nonneg (by omega:0≤1-c) (by omega:0≤b)
        have he:N-(d-b)=d*(a-1)+(1-c)*b:=by dsimp [N];grind
        omega
    right; exact ⟨ha,hc,by dsimp [N] at hgt;omega,by omega⟩
#print axioms primitive_no_interior
#print axioms fundamental_triangle_lattice
#print axioms crossing_split
end R188Interface
