import LPEvents
namespace LPLine
open Set Finset
noncomputable section
variable {I J : Type*} [Fintype I][Fintype J][DecidableEq I][DecidableEq J]

def tr (A:AMat I J) : AMat J I := fun i j=> A j i
def dualSlack (d:Data I J) (y:V J) (i:I) := dot (tr d.1 i) y - d.2.2 i
def dualFeasible (d:Data I J) (y:V J) := (∀j, 0≤y j) ∧ ∀i,0≤dualSlack d y i
def cert (d:Data I J) (x:V I) (y:V J) := x∈feasible d.1 d.2.1 ∧ dualFeasible d y ∧ dot d.2.2 x=dot d.2.1 y

theorem adjoint_id (A:AMat I J) (x:V I) (y:V J) :
    (∑ i,dot (tr A i) y*x i) = ∑ j,dot (A j) x*y j := by
  simp only [dot,tr,sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl;intro i _
  ring

theorem gap_decomp (d:Data I J) (x:V I) (y:V J) :
    dot d.2.1 y - dot d.2.2 x = (∑ i,dualSlack d y i*x i) + ∑j,slack d.1 d.2.1 (Sum.inr j) x*y j := by
  simp only [dualSlack,slack,sub_mul,sum_sub_distrib]
  rw [adjoint_id]
  unfold dot
  ring

theorem weak_dual (d:Data I J) (x:V I) (y:V J) (hx:x∈feasible d.1 d.2.1) (hy:dualFeasible d y) :
    dot d.2.2 x ≤ dot d.2.1 y := by
  apply sub_nonneg.mp
  rw [gap_decomp]
  exact add_nonneg (sum_nonneg (fun i _=>mul_nonneg (hy.2 i) (hx (Sum.inl i))))
    (sum_nonneg (fun j _=>mul_nonneg (hx (Sum.inr j)) (hy.1 j)))

theorem cert_opt {d:Data I J} {x:V I} {y:V J} (h : cert d x y) : optimum (feasible d.1 d.2.1) (dot d.2.2) x := by
  refine ⟨h.1,?_⟩; intro z hz; rw [h.2.2]; exact weak_dual _ _ _ hz h.2.1

theorem cert_complement {d:Data I J} {x:V I} {y:V J} (h:cert d x y) :
    (∀i,0<x i → dualSlack d y i=0) ∧ (∀j,0<y j → slack d.1 d.2.1 (Sum.inr j) x=0) := by
  have hx (i:I) : 0≤dualSlack d y i*x i := mul_nonneg (h.2.1.2 i) (h.1 (Sum.inl i))
  have hy (j:J) : 0≤slack d.1 d.2.1 (Sum.inr j) x*y j := mul_nonneg (h.1 (Sum.inr j)) (h.2.1.1 j)
  have hsum := gap_decomp d x y
  rw [h.2.2,sub_self] at hsum
  have h1 := sum_nonneg (s:=univ) (fun i _=>hx i)
  have h2 := sum_nonneg (s:=univ) (fun j _=>hy j)
  constructor
  · intro i hi
    have hle := single_le_sum (fun i _=>hx i) (mem_univ i)
    exact (mul_eq_zero.mp (show dualSlack d y i*x i=0 by linarith [hx i])).resolve_right hi.ne'
  · intro j hj
    have hle := single_le_sum (fun j _=>hy j) (mem_univ j)
    exact (mul_eq_zero.mp (show slack d.1 d.2.1 (Sum.inr j) x*y j=0 by linarith [hy j])).resolve_right hj.ne'

def positives {K : Type*} [Fintype K] (x:V K) := Finset.univ.filter fun i=>0<x i
def tightRows (d:Data I J) (x:V I) := Finset.univ.filter fun j=>slack d.1 d.2.1 (Sum.inr j) x=0
def tightCols (d:Data I J) (y:V J) := Finset.univ.filter fun i=>dualSlack d y i=0

theorem cert_counts {d:Data I J} {x:V I} {y:V J} (h:cert d x y)
    (hp:(tightRows d x).card≤(positives x).card)
    (hd:(tightCols d y).card≤(positives y).card) :
    tightRows d x=positives y ∧ tightCols d y=positives x ∧ (positives x).card=(positives y).card := by
  obtain ⟨h1,h2⟩ := cert_complement h
  have hs1 : positives x⊆tightCols d y := by intro i hi; simpa [tightCols] using h1 i (by simpa [positives] using hi)
  have hs2 : positives y⊆tightRows d x := by intro j hj; simpa [tightRows] using h2 j (by simpa [positives] using hj)
  have h3 := Finset.card_le_card hs1
  have h4 := Finset.card_le_card hs2
  exact ⟨(Finset.eq_of_subset_of_card_le hs2 (by omega)).symm,(Finset.eq_of_subset_of_card_le hs1 (by omega)).symm,by omega⟩

#print axioms cert_counts
end
end LPLine
