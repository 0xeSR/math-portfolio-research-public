import PNormalAssembly
open Finset
open scoped NNReal
noncomputable section
namespace PNormalUpper
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def savedMult (p : ℝ) : List (I×J) → (I→J→ℝ) → Finset I → Finset J → ℝ≥0
  | [],_,_,_ => 0
  | ij::ps,A,R,C => multEnergy p A R ij.1 ij.2+
       savedMult p ps (schur A ij.1 ij.2) (R.erase ij.1) (C.erase ij.2)

def savedRow (p : ℝ) : List (I×J) → (I→J→ℝ) → Finset I → Finset J → ℝ≥0
  | [],_,_,_ => 0
  | ij::ps,A,R,C => rowEnergy p A ij.1 C+
       savedRow p ps (schur A ij.1 ij.2) (R.erase ij.1) (C.erase ij.2)

theorem l_energy (p:ℝ) (hp:0<p) (ps:List (I×J)) (A:I→J→ℝ)
    (R:Finset I) (C:Finset J) (h:Legal ps A R C) :
    energy p (lFactor ps A R C) R C = (ps.length:ℝ≥0)+savedMult p ps A R C := by
  induction ps generalizing A R C with
  | nil =>
    obtain ⟨hR,hC⟩ := h
    simp [hR,hC,energy,savedMult]
  | cons ij ps ih =>
    obtain ⟨hi,hj,hn,ht⟩ := h
    let i:=ij.1
    let j:=ij.2
    let L:=lFactor (ij::ps) A R C
    let L' := lFactor ps (schur A i j) (R.erase i) (C.erase j)
    have hcol : (∑ r∈R,power p (L r j))=1+multEnergy p A R i j := by
      have he : (∑ r∈R,power p (L r j))=power p (L i j)+∑ r∈R.erase i,power p (L r j) := by
        rw [←sum_erase_add R (fun r=>power p (L r j)) hi,add_comm]
      rw [he]
      have hdiag : L i j=1 := by simp [L,lFactor,mult,hi,hn,i,j]
      rw [hdiag]
      have hsum : (∑ r∈R.erase i,power p (L r j))=multEnergy p A R i j := by
        unfold multEnergy
        apply sum_congr rfl; intro r hr
        simp [L,lFactor,i,j,mem_of_mem_erase hr]
      rw [hsum]
      simp [power]
    have hrest : (∑ k∈C.erase j,∑ r∈R,power p (L r k))=energy p L' (R.erase i) (C.erase j) := by
      unfold energy rowEnergy
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro k hk
      have hsum : (∑ r∈R,power p (L r k))=power p (L i k)+∑ r∈R.erase i,power p (L r k) := by
        rw [←sum_erase_add R (fun r=>power p (L r k)) hi,add_comm]
      rw [hsum]
      have hz : L i k=0 := by simp [L,lFactor,i,j,ne_of_mem_erase hk]
      rw [hz,power_zero hp,zero_add]
      apply sum_congr rfl; intro r hr
      simp [L,L',lFactor,i,j,ne_of_mem_erase hr,ne_of_mem_erase hk]
    change energy p L R C = _
    unfold energy rowEnergy
    rw [sum_comm]
    have he : (∑ k∈C,∑ r∈R,power p (L r k))=(∑ r∈R,power p (L r j))+
        ∑ k∈C.erase j,∑ r∈R,power p (L r k) := by
      rw [←sum_erase_add C (fun k=>∑ r∈R,power p (L r k)) hj,add_comm]
    rw [he,hcol,hrest]
    have hrec : energy p L' (R.erase i) (C.erase j)=
        (ps.length:ℝ≥0)+savedMult p ps (schur A i j) (R.erase i) (C.erase j) := ih _ _ _ ht
    rw [hrec]
    simp [savedMult,i,j]
    ring

theorem u_energy (p:ℝ) (hp:0<p) (ps:List (I×J)) (A:I→J→ℝ)
    (R:Finset I) (C:Finset J) (h:Legal ps A R C) :
    energy p (uFactor ps A R C) C C = savedRow p ps A R C := by
  induction ps generalizing A R C with
  | nil =>
    obtain ⟨hR,hC⟩ := h
    simp [hC,energy,savedRow]
  | cons ij ps ih =>
    obtain ⟨hi,hj,hn,ht⟩ := h
    let i:=ij.1
    let j:=ij.2
    let U:=uFactor (ij::ps) A R C
    let U' := uFactor ps (schur A i j) (R.erase i) (C.erase j)
    have hrow : rowEnergy p U j C = rowEnergy p A i C := by
      unfold rowEnergy
      apply sum_congr rfl; intro k hk
      simp [U,uFactor,i,j,hk]
    have hrest : (∑ k∈C.erase j,rowEnergy p U k C)=energy p U' (C.erase j) (C.erase j) := by
      unfold energy
      apply sum_congr rfl; intro k hk
      unfold rowEnergy
      have hsum : (∑ c∈C,power p (U k c))=power p (U k j)+∑ c∈C.erase j,power p (U k c) := by
        rw [←sum_erase_add C (fun c=>power p (U k c)) hj,add_comm]
      rw [hsum]
      have hz : U k j=0 := by simp [U,uFactor,i,j,ne_of_mem_erase hk]
      rw [hz,power_zero hp,zero_add]
      apply sum_congr rfl; intro c hc
      simp [U,U',uFactor,i,j,ne_of_mem_erase hk,ne_of_mem_erase hc]
    change energy p U C C = _
    unfold energy
    have he : (∑ k∈C,rowEnergy p U k C)=rowEnergy p U j C+∑ k∈C.erase j,rowEnergy p U k C := by
      rw [←sum_erase_add C (fun k=>rowEnergy p U k C) hj,add_comm]
    rw [he,hrow,hrest]
    have hrec : energy p U' (C.erase j) (C.erase j)=
        savedRow p ps (schur A i j) (R.erase i) (C.erase j) := ih _ _ _ ht
    rw [hrec]
    rfl

#print axioms l_energy
#print axioms u_energy
end PNormalUpper
