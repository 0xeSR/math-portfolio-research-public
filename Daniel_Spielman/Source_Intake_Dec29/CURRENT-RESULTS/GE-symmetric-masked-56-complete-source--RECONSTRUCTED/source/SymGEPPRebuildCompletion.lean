import SpielmanSymGEPPActual
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
open Finset Matrix
namespace SymGEPPRecovery
noncomputable section

/-- Column independence of the current active submatrix, retaining original row labels. -/
def ColIndependent {n:ℕ} (A:Mat n) (S T:Finset (Ix n)) : Prop :=
  ∀ x:Ix n→ℝ, (∀ j, j∉T→x j=0) → (∀ i∈S, ∑ j,A i j*x j=0) → ∀ j,x j=0

theorem det_independent {n:ℕ} (A:Mat n) (hd:Matrix.det (A:Matrix (Ix n) (Ix n) ℝ)≠0) :
    ColIndependent A univ univ := by
  intro x hx h j
  have hmul : Matrix.mulVec (A:Matrix (Ix n) (Ix n) ℝ) x=0 := by
    ext i; exact h i (mem_univ _)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hmul
  exact congrFun hz j

theorem nonzero_col {n:ℕ} {A:Mat n} {S T:Finset (Ix n)} (h:ColIndependent A S T) {c:Ix n} (hc:c∈T) :
    ∃ r∈S,A r c≠0 := by
  classical
  by_contra! hbad
  let x : Ix n→ℝ := fun j=>if j=c then 1 else 0
  have hsupport : ∀ j,j∉T→x j=0 := by intro j hj; simp [x,show j≠c by intro h;subst j;contradiction]
  have hsum : ∀ i∈S,∑ j,A i j*x j=0 := by
    intro i hi; simp [x,mul_ite,hbad i hi]
  have hh := h x hsupport hsum c
  simp [x] at hh

theorem independent_pivot {n:ℕ} {A:Mat n} {S T:Finset (Ix n)} (h:ColIndependent A S T)
    {r c:Ix n} (hr:r∈S) (hc:c∈T) (hp:A r c≠0) : ColIndependent (step A r c) (S.erase r) (T.erase c) := by
  classical
  intro x hx hAx
  have hxc : x c=0 := hx c (by simp)
  let b := ∑ j,A r j*x j
  let y : Ix n→ℝ := fun j=>x j-(if j=c then b/A r c else 0)
  have hys : ∀ j,j∉T→y j=0 := by
    intro j hj; have hnot:j∉T.erase c:=fun hmem=>hj (mem_of_mem_erase hmem)
    have hne:j≠c:=fun hh=>hj (hh.symm ▸ hc)
    simp [y,hx j hnot,hne]
  have hsum (i:Ix n): (∑ j,A i j*y j)=(∑ j,A i j*x j)-A i c*(b/A r c) := by
    simp only [y,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  have hyA : ∀ i∈S,∑ j,A i j*y j=0 := by
    intro i hi; rw [hsum]
    by_cases hir:i=r
    · subst i; change b-A r c*(b/A r c)=0; field_simp <;> ring
    · have hh := hAx i (mem_erase.mpr ⟨hir,hi⟩)
      simp only [step,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum] at hh
      change (∑ j,A i j*x j)-(A i c/A r c)*b=0 at hh
      have he : A i c*(b/A r c)=(A i c/A r c)*b := by ring
      rw [he]; exact hh
  have hy0 := h y hys hyA
  intro j
  by_cases hne:j=c
  · simpa [hne] using hxc
  · simpa [y,hne] using hy0 j

theorem maximizing_nonzero {n:ℕ} {A:Mat n} {S T:Finset (Ix n)} (h:ColIndependent A S T)
    {c r:Ix n} (hc:c∈T) (hmax:∀ s∈S,|A s c| ≤ |A r c|) : A r c≠0 := by
  obtain ⟨s,hs,hn⟩ := nonzero_col h hc
  exact abs_pos.mp ((abs_pos.mpr hn).trans_le (hmax s hs))

/-- Successful completion with partial pivots in the prescribed column order. -/
def Complete {n:ℕ} : Mat n→Finset (Ix n)→List (Ix n)→Prop
| _,_,[]=>True
| A,S,c::L=>∃ r∈S,A r c≠0 ∧ (∀ s∈S,|A s c| ≤ |A r c|) ∧ Complete (step A r c) (S.erase r) L

theorem complete_from_independent {n:ℕ} (L:List (Ix n)) (hL:L.Nodup) (A:Mat n) (S:Finset (Ix n))
    (h:ColIndependent A S L.toFinset) : Complete A S L := by
  classical
  induction L generalizing A S with
  | nil=>trivial
  | cons c L ih=>
    have hc:c∈(c::L).toFinset:=by simp
    obtain ⟨s,hs,hn⟩ := nonzero_col h hc
    have hS:S.Nonempty:=⟨s,hs⟩
    obtain ⟨r,hr,he⟩:=exists_mem_eq_sup' hS (fun r=>|A r c|)
    have hm:∀ z∈S,|A z c| ≤ |A r c|:=by intro z hz;rw [←he];exact le_sup' (fun z:Ix n=>|A z c|) hz
    have hp:=maximizing_nonzero h hc hm
    have hnew:=independent_pivot h hr hc hp
    have hcols : (c::L).toFinset.erase c=L.toFinset := by
      have hnot:c∉L:= (List.nodup_cons.mp hL).1
      ext j; by_cases hj:j=c <;> simp_all
    rw [hcols] at hnew
    exact ⟨r,hr,hp,hm,ih (List.nodup_cons.mp hL).2 _ _ hnew⟩

open Classical in
def actRows (n k:ℕ):Finset (Ix n):=univ.filter (active k)
def colActive {n:ℕ} (k:ℕ) : Ix n→Prop
| .inl i=>k ≤ i.val
| .inr _=>True
open Classical in
def actCols (n k:ℕ):Finset (Ix n):=univ.filter (colActive k)

theorem row_erase {n k:ℕ} (hk:k<n+1) : actRows n (k+1)=(actRows n k).erase (bRow ⟨k,hk⟩) := by
  classical
  ext i;cases i with
  | inl i=>simp [actRows,active,bRow]
  | inr i=>
    simp [actRows,active,bRow,Fin.ext_iff]
    omega

theorem col_erase {n k:ℕ} (hk:k<n+1) : actCols n (k+1)=(actCols n k).erase (lCol ⟨k,hk⟩) := by
  classical
  ext i;cases i with
  | inr i=>simp [actCols,colActive,lCol]
  | inl i=>simp [actCols,colActive,lCol,Fin.ext_iff];omega

theorem prefix_independent {n:ℕ} (A:Mat n) (hd:Matrix.det (A:Matrix (Ix n) (Ix n) ℝ)≠0)
    (hprefix:∀ (k:ℕ) (hk:k<n) (r:Ix n), active k r → r ≠ bRow (⟨k,by omega⟩:Side n)→
      |trace A k r (lCol ⟨k,by omega⟩)| < |trace A k (bRow ⟨k,by omega⟩) (lCol ⟨k,by omega⟩)|)
    (k:ℕ) (hk:k≤n) : ColIndependent (trace A k) (actRows n k) (actCols n k) := by
  induction k with
  | zero =>
    have hr:actRows n 0=univ:=by ext r;cases r <;> simp [actRows,active]
    have hc:actCols n 0=univ:=by ext r;cases r <;> simp [actCols,colActive]
    rw [hr,hc]; exact det_independent A hd
  | succ k ih=>
    have hkn:k<n:=by omega
    have h:=ih (by omega)
    let r:=bRow (⟨k,by omega⟩:Side n)
    let c:=lCol (⟨k,by omega⟩:Side n)
    have hr:r∈actRows n k:=by simp [r,actRows,active,bRow]
    have hc:c∈actCols n k:=by simp [c,actCols,colActive,lCol]
    have hm:∀ s∈actRows n k, |trace A k s c| ≤ |trace A k r c|:=by
      intro s hs;by_cases he:s=r
      · subst s;exact le_rfl
      · exact (hprefix k hkn s (by simpa [actRows] using hs) he).le
    have hp := maximizing_nonzero h hc hm
    have hnew:=independent_pivot h hr hc hp
    rw [row_erase (show k<n+1 by omega),col_erase (show k<n+1 by omega),trace,dif_pos hkn]
    exact hnew

/-- The actual legal large next pivot belongs to a successful complete GEPP.
    Every prescribed ordering of remaining columns admits ordinary legal partial pivots. -/
theorem actual_complete_large {n:ℕ} (g:Noise n) (hg:g∈largeEvent n)
    (hd:Matrix.det (normalized g:Matrix (Ix n) (Ix n) ℝ)≠0) :
    ∃ r:Ix n,active n r ∧ (∀ s:Ix n,active n s→|trace (normalized g) n s (lCol (Fin.last n))| ≤ |trace (normalized g) n r (lCol (Fin.last n))|) ∧
      (1/3:ℝ)*(4/3)^n≤|trace (normalized g) n r (lCol (Fin.last n))|/(entryMax (normalized g):ℝ) ∧
      trace (normalized g) n r (lCol (Fin.last n)) ≠ 0 ∧
      (∀ L:List (Ix n), L.Nodup→L.toFinset=(actCols n n).erase (lCol (Fin.last n))→
        Complete (step (trace (normalized g) n) r (lCol (Fin.last n))) ((actRows n n).erase r) L) := by
  obtain ⟨hpref,r,hr,hm,hl⟩ := hg
  have h := prefix_independent (normalized g) hd hpref n le_rfl
  have hr' : r∈actRows n n := by simpa [actRows] using hr
  have hc : lCol (Fin.last n)∈actCols n n := by simp [actCols,colActive,lCol]
  have hmax : ∀ s∈actRows n n,|trace (normalized g) n s (lCol (Fin.last n))| ≤ |trace (normalized g) n r (lCol (Fin.last n))|:=by intro s hs;exact hm s (by simpa [actRows] using hs)
  have hp := maximizing_nonzero h hc hmax
  have hnext := independent_pivot h hr' hc hp
  refine ⟨r,hr,hm,hl,hp,?_⟩
  intro L hL hset
  apply complete_from_independent L hL
  rwa [hset]

#print axioms independent_pivot
#print axioms complete_from_independent
#print axioms actual_complete_large
end
end SymGEPPRecovery
