import PositiveSlotsBridge
import Mathlib.Analysis.RCLike.Lemmas
open Complex Polynomial Finset FFCPolar
open scoped ComplexConjugate
namespace RankTwo
noncomputable section

theorem pos_coeff_nn {k:ℕ}{a:A}(ha:Pos k a)(j:ℕ):0≤a j := by
  obtain ⟨r,hr,rfl⟩:=pos_as_list ha
  rcases j with _|(_|(_|j))
  · simp [rooted]
  · exact (newton ha).2.1
  · exact (newton ha).2.2.1
  · unfold rooted
    exact div_nonneg (sum_nonneg (fun s _=>prod_nonneg (fun i _=>hr i))) (Nat.cast_nonneg _)

theorem left_nonzero {d:ℕ}{a:A}(h0:a 0=1)(h:∀j,0≤a j){x:ℝ}(hx:x<0):
    (arrPoly d a).eval x≠0 := by
  let y := -x
  have hy : 0<y := by dsimp [y];linarith
  have hsum : 0 < ∑j∈range (d+1),(d.choose j:ℝ)*a j*y^(d-j) := by
    apply lt_of_lt_of_le (b:=(d.choose 0:ℝ)*a 0*y^(d-0))
    · simp [h0,pow_pos hy]
    · apply single_le_sum (s:=range (d+1)) (f:=fun j=>(d.choose j:ℝ)*a j*y^(d-j))
        (fun j _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h j)) (pow_nonneg hy.le _))
      simp
  have he : (arrPoly d a).eval x=(-1:ℝ)^d*(∑j∈range (d+1),(d.choose j:ℝ)*a j*y^(d-j)) := by
    rw [eval_arrPoly,fromCoeffs,mul_sum]
    apply sum_congr rfl;intro j hj
    have hdj:j≤d := Nat.le_of_lt_succ (mem_range.mp hj)
    have hyx : x=(-1)*y := by dsimp [y]; ring
    rw [hyx,mul_pow]
    have e := pow_add (-1:ℝ) j (d-j)
    rw [Nat.add_sub_of_le hdj] at e
    linear_combination -(d.choose j:ℝ)*a j*y^(d-j)*e
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hsum.ne'

private lemma splits_of_stable_real (p:ℝ[X])(hn:p≠0)(hp:Stable (p.map ofRealHom)): p.Splits := by
  apply Polynomial.Splits.of_splits_map ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have he : (p.map ofRealHom).eval z=0 := (mem_roots (Polynomial.map_ne_zero hn)).mp hz
  have ha : aeval z p=0 := by simpa only [aeval_def,eval₂_eq_eval_map] using he
  have hc : aeval (conj z) p=0 := by rw [aeval_conj,ha,map_zero]
  have hec : (p.map ofRealHom).eval (conj z)=0 := by simpa only [aeval_def,eval₂_eq_eval_map] using hc
  have hle : z.im≤0 := by by_contra! h;exact hp z h he
  have hge : (conj z).im≤0 := by by_contra! h;exact hp _ h hec
  have him : z.im=0 := by simp only [Complex.conj_im] at hge;linarith
  exact ⟨z.re,Complex.ext rfl (by simpa only [ofRealHom_eq_coe,ofReal_im] using him.symm)⟩

private lemma root_vector_for_pos {d:ℕ}(p:ℝ[X])(hdeg:p.natDegree=d)(hmon:p.Monic)
    (hreal:p.Splits)(hneg:∀ x:ℝ,x<0→p.eval x≠0):
    ∃ r:Fin d→ℝ,(∀i,0≤r i)∧p=∏i,(X-Polynomial.C (r i)) := by
  let l:=p.roots.toList
  have hl : l.length=d := (Multiset.length_toList _).trans (hreal.natDegree_eq_card_roots.symm.trans hdeg)
  have he : ∃r:Fin l.length→ℝ,(∀i,0≤r i)∧p=∏i,(X-Polynomial.C (r i)) := by
    refine ⟨fun i=>l[i.1],?_,?_⟩
    · intro i;by_contra! hi
      have hh := Multiset.mem_toList.mp (show l[i.1]∈l from List.getElem_mem i.isLt)
      exact hneg _ hi ((mem_roots hmon.ne_zero).mp hh)
    · rw [Fin.prod_univ_fun_getElem l (fun a:ℝ=>X-Polynomial.C a),Multiset.prod_map_toList]
      exact hreal.eq_prod_roots_of_monic hmon
  rw [←hl]; exact he

/-- Full positive-positive root-closure provider; includes arbitrary zeros in both root arrays. -/
theorem positive_positive_closed {k:ℕ}{a b:A}(ha:Pos k a)(hb:Pos k b):Pos k (prodA a b) := by
  let c:=prodA a b
  have h0 : c 0=1 := by simp [c,prodA,(newton ha).1,(newton hb).1]
  have hm := arr_monic (k+2) c h0
  have hd := arr_degree (k+2) c h0
  have hc : ∀j,0≤c j := fun j => mul_nonneg (pos_coeff_nn ha j) (pos_coeff_nn hb j)
  have hs := splits_of_stable_real (arrPoly (k+2) c) hm.ne_zero (positive_product_stable ha hb)
  obtain ⟨r,hr,hP⟩ := root_vector_for_pos _ hd hm hs (fun x hx=>left_nonzero h0 hc hx)
  have ht : tailZero (k+2) c := by intro j hj;simp [c,prodA,pos_tail ha j hj]
  have he : c=rooted r := arr_injective ht (rooted_tail r) (hP.trans (arr_roots_prod r).symm)
  change Pos k c
  rw [he];exact Pos.roots r hr

theorem common_closed_unconditional {k:ℕ}{a b:A}(ha:Common k a)(hb:Common k b):Common k (prodA a b) :=
  common_closed (fun _ _ h1 h2=>positive_positive_closed h1 h2) ha hb

#print axioms positive_positive_closed
#print axioms common_closed_unconditional
end
end RankTwo
