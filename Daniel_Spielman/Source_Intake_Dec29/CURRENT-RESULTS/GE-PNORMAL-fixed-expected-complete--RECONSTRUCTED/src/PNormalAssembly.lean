import SpielmanPNormalUpperAlgebra
open Finset
open scoped NNReal
noncomputable section
namespace PNormalUpper
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- The exact legal pivot path, ending when every row and column has been used. -/
def Legal : List (I×J) → (I→J→ℝ) → Finset I → Finset J → Prop
  | [],_,R,C => R=∅ ∧ C=∅
  | ij::ps,A,R,C => ij.1∈R ∧ ij.2∈C ∧ A ij.1 ij.2≠0 ∧
      Legal ps (schur A ij.1 ij.2) (R.erase ij.1) (C.erase ij.2)

/-- Left factor in original row indexing and original column labels, pivot
columns indexed by their chronological labels. -/
def lFactor : List (I×J) → (I→J→ℝ) → Finset I → Finset J → I→J→ℝ
  | [],_,_,_ => fun _ _=>0
  | ij::ps,A,R,C => fun r k =>
    if k=ij.2 then if r∈R then mult A ij.1 r ij.2 else 0
    else if r=ij.1 then 0
    else lFactor ps (schur A ij.1 ij.2) (R.erase ij.1) (C.erase ij.2) r k

def uFactor : List (I×J) → (I→J→ℝ) → Finset I → Finset J → J→J→ℝ
  | [],_,_,_ => fun _ _=>0
  | ij::ps,A,R,C => fun k c =>
    if k=ij.2 then if c∈C then A ij.1 c else 0
    else if c=ij.2 then 0
    else uFactor ps (schur A ij.1 ij.2) (R.erase ij.1) (C.erase ij.2) k c

theorem legal_pair_mem (ps : List (I×J)) (A : I→J→ℝ) (R : Finset I) (C : Finset J)
    (h : Legal ps A R C) (ij : I×J) (hij : ij∈ps) : ij.1∈R ∧ ij.2∈C := by
  induction ps generalizing A R C with
  | nil => simp at hij
  | cons a ps ih =>
    simp only [List.mem_cons] at hij
    obtain ⟨hi,hj,hn,ht⟩ := h
    rcases hij with e|e
    · subst ij; exact ⟨hi,hj⟩
    · obtain ⟨hr,hc⟩ := ih _ _ _ ht e
      exact ⟨mem_of_mem_erase hr,mem_of_mem_erase hc⟩

/-- Reconstruction in original indexing; ordering the rows by the pivots
is precisely the permutation P in PA=LU. -/
theorem factor_product (ps : List (I×J)) (A : I→J→ℝ) (R : Finset I) (C : Finset J)
    (h : Legal ps A R C) (r : I) (c : J) (hr : r∈R) (hc : c∈C) :
    A r c=∑ k∈C,lFactor ps A R C r k*uFactor ps A R C k c := by
  induction ps generalizing A R C with
  | nil =>
    obtain ⟨hR,_⟩ := h
    simp [hR] at hr
  | cons ij ps ih =>
    obtain ⟨hi,hj,hn,ht⟩ := h
    let i := ij.1
    let j := ij.2
    let L := lFactor (ij::ps) A R C
    let U := uFactor (ij::ps) A R C
    change A r c=∑ k∈C,L r k*U k c
    have hsplit : (∑ k∈C,L r k*U k c)=L r j*U j c+∑ k∈C.erase j,L r k*U k c := by
      rw [←sum_erase_add C (fun k=>L r k*U k c) hj, add_comm]
    rw [hsplit]
    have hLj : L r j=mult A i r j := by simp [L,lFactor,i,j,hr]
    have hUj : U j c=A i c := by simp [U,uFactor,i,j,hc]
    rw [hLj,hUj]
    by_cases he : r=i
    · have hmult : mult A i r j=1 := by simp [mult,he,hn,i,j]
      have hz : (∑ k∈C.erase j,L r k*U k c)=0 := by
        apply sum_eq_zero; intro k hk
        have hkj := ne_of_mem_erase hk
        simp [L,lFactor,i,j,he,hkj]
      rw [hmult,hz,he,one_mul,add_zero]
    · by_cases hec : c=j
      · have hz : (∑ k∈C.erase j,L r k*U k c)=0 := by
          apply sum_eq_zero; intro k hk
          have hkj := ne_of_mem_erase hk
          simp [U,uFactor,i,j,hec,hkj]
        rw [hz,add_zero,hec,mult,div_mul_cancel₀ _ hn]
      · have her := mem_erase.mpr ⟨he,hr⟩
        have hecc := mem_erase.mpr ⟨hec,hc⟩
        have hrec := ih _ _ _ ht her hecc
        have hs : (∑ k∈C.erase j,L r k*U k c)=schur A i j r c := by
          rw [hrec]
          apply sum_congr rfl; intro k hk
          have hkj := ne_of_mem_erase hk
          simp [L,U,lFactor,uFactor,i,j,hkj,he,hec]
        rw [hs,schur]
        ring

/-- On the pivot-order indexing both factors are triangular. -/
theorem factor_triangular (ps : List (I×J)) (A : I→J→ℝ) (R : Finset I) (C : Finset J)
    (h : Legal ps A R C) :
    ps.Pairwise (fun a b => lFactor ps A R C a.1 b.2=0 ∧ uFactor ps A R C b.2 a.2=0) := by
  induction ps generalizing A R C with
  | nil => exact List.Pairwise.nil
  | cons ij ps ih =>
    obtain ⟨hi,hj,hn,ht⟩ := h
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      obtain ⟨hr,hc⟩ := legal_pair_mem ps _ _ _ ht b hb
      have hjb := ne_of_mem_erase hc
      simp [lFactor,uFactor,hjb]
    · have hh := ih _ _ _ ht
      apply hh.imp_of_mem
      intro a b ha hb hab
      obtain ⟨haR,haC⟩ := legal_pair_mem ps _ _ _ ht a ha
      obtain ⟨hbR,hbC⟩ := legal_pair_mem ps _ _ _ ht b hb
      simp [lFactor,uFactor,ne_of_mem_erase haR,ne_of_mem_erase haC,ne_of_mem_erase hbC,hab]

theorem factor_diag (ps : List (I×J)) (A : I→J→ℝ) (R : Finset I) (C : Finset J)
    (h : Legal ps A R C) (a : I×J) (ha : a∈ps) :
    lFactor ps A R C a.1 a.2=1 ∧ uFactor ps A R C a.2 a.2≠0 := by
  induction ps generalizing A R C with
  | nil => simp at ha
  | cons ij ps ih =>
    obtain ⟨hi,hj,hn,ht⟩ := h
    rcases List.mem_cons.mp ha with e|e
    · subst a
      simp [lFactor,uFactor,mult,hi,hj,hn]
    · obtain ⟨haR,haC⟩ := legal_pair_mem ps _ _ _ ht a e
      have hrec := ih _ _ _ ht e
      simpa [lFactor,uFactor,ne_of_mem_erase haR,ne_of_mem_erase haC] using hrec

#print axioms factor_product
#print axioms factor_triangular
#print axioms factor_diag
end PNormalUpper
