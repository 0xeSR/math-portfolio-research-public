import HarmonicSlot
import Mathlib.Analysis.Complex.Polynomial.Basic
open Finset Complex Polynomial
namespace FFCPolar
noncomputable section
def Stable (p : ℂ[X]) := ∀ z : ℂ,0<z.im → p.eval z≠0
def slot (n:ℕ) (u:ℂ) (p:ℂ[X]) := p+C ((n:ℂ)⁻¹)*(C u-X)*p.derivative

private theorem prod_log {d:ℕ}(r:Fin d→ℂ)(s:Finset (Fin d))(z:ℂ)(hn:∀i∈s,z-r i≠0):
 (∏i∈s,(X-C (r i))).derivative.eval z =
 (∏i∈s,(z-r i))*(∑i∈s,(z-r i)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,derivative_mul,eval_add,eval_mul,eval_mul,
      derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,one_mul,
      eval_prod,eval_sub,eval_X,eval_C,ih (fun j hj => hn j (mem_insert_of_mem hj)),
      sum_insert hi,prod_insert hi]
    simp only [eval_sub,eval_X,eval_C]
    have hni := hn i (mem_insert_self _ _)
    field_simp [hni] <;> ring

/-- Complete elementary polarization-slot stability preserver. No structural
stability-preserver theorem is a premise: roots and their locations are obtained from FTA. -/
theorem slot_stable {n:ℕ} (hn:0<n) {u:ℂ}(hu:0<u.im)
    (p:ℂ[X])(hp:Stable p)(hd:p.natDegree≤n): Stable (slot n u p) := by
  let L := p.roots.toList
  let m := L.length
  let r : Fin m → ℂ := fun i=>L[i.1]
  have hcard := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have hm : m=p.natDegree := (Multiset.length_toList _).trans hcard.symm
  have hp0 : p ≠ 0 := by
    intro hz; have h := hp I (by simp); simp [hz] at h
  have hfac : C p.leadingCoeff*(∏ i,(X-C (r i)))=p := by
    dsimp [m,r,L];rw [Fin.prod_univ_fun_getElem p.roots.toList (fun c:ℂ => X - C c),Multiset.prod_map_toList]
    exact C_leadingCoeff_mul_prod_multiset_X_sub_C hcard.symm
  have hr : ∀i,(r i).im≤0 := by
    intro i; by_contra! hi
    have mem : r i∈p.roots := Multiset.mem_toList.mp (List.getElem_mem i.isLt)
    exact hp _ hi ((Polynomial.mem_roots hp0).mp mem)
  intro z hz
  have hnz : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  rcases Nat.eq_zero_or_pos m with hm0|hm0
  · have hdeg : p.natDegree=0 := hm.symm.trans hm0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have dd := congrArg Polynomial.derivative hc
    simp only [derivative_C] at dd
    simpa [slot,dd] using hp z hz
  have ht := split_boundary hm0 (hm ▸ hd) hz r hr
  let T := ∑i,(z-r i)⁻¹
  have hT : T≠0 := ht.1
  have hnd : ∀i∈(univ:Finset (Fin m)),z-r i≠0 := by
    intro i _ he
    have ee:=congrArg Complex.im he
    simp only [Complex.sub_im,Complex.zero_im] at ee
    linarith [hr i]
  have derivLog : p.derivative.eval z=p.eval z*T := by
    nth_rw 1 [←hfac]
    nth_rw 2 [←hfac]
    simp only [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C,
      prod_log r univ z hnd,eval_prod,eval_sub,eval_X,eval_C]
    dsimp [T];ring
  intro h
  unfold slot at h
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,derivLog] at h
  have he : u=z-(n:ℂ)/T := by
    apply (eq_sub_iff_add_eq).mpr
    apply (mul_right_cancel₀ hT)
    rw [add_mul,div_mul_cancel₀ _ hT]
    apply (mul_left_cancel₀ (hp z hz))
    field_simp [hnz] at h
    linear_combination h
  have im := congrArg Complex.im he
  linarith [ht.2]
#print axioms slot_stable
end
end FFCPolar
