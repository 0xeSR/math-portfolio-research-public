import ExactWeightedProduct
import ZeroSlots
open Finset Polynomial Complex FFCPolar RankTwo
namespace FFCPolar
noncomputable section

lemma arr_roots_prod {k:ℕ}(r:Fin (k+2)→ℝ):
 arrPoly (k+2) (rooted r) = ∏ i,(X-Polynomial.C (r i)) := by
  apply Polynomial.funext;intro x
  rw [eval_arrPoly,rooted_as_product]
  simp only [eval_prod,eval_sub,eval_X,eval_C]

lemma char_list {k:ℕ}(r:Fin (k+2)→ℝ):
 charP ((List.ofFn r).map (fun t:ℝ=>(t:ℂ)))=(arrPoly (k+2) (rooted r)).map ofRealHom := by
  rw [arr_roots_prod,Polynomial.map_prod]
  simp only [charP,List.map_ofFn,List.prod_ofFn,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,ofRealHom_eq_coe,Function.comp_apply]

lemma rooted_input_stable {k:ℕ}(r:Fin (k+2)→ℝ):
 Stable ((arrPoly (k+2) (rooted r)).map ofRealHom) := by
  intro z hz
  rw [arr_roots_prod,Polynomial.map_prod,eval_prod]
  apply prod_ne_zero_iff.mpr;intro i _ 
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,ofRealHom_eq_coe,
    eval_sub,eval_X,eval_C]
  intro h
  have hh := congrArg Complex.im (sub_eq_zero.mp h)
  simp at hh;linarith

lemma char_perm {L M:List ℂ}(he:L.Perm M): charP L = charP M :=
  (he.map (fun t => X-Polynomial.C t)).prod_eq

private theorem arrange (l:List ℝ) (hl:∀t∈l,0≤t):
  ∃m:ℕ,∃ bs:List ℝ,(∀b∈bs,0<b) ∧ (List.replicate m 0 ++ bs).Perm l := by
  induction l with
  | nil => exact ⟨0,[],by simp,List.Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨m,bs,hb,he⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    rcases (hl x List.mem_cons_self).eq_or_lt with h|h
    · subst x; exact ⟨m+1,bs,hb,by simpa [List.replicate_succ] using he.cons 0⟩
    · refine ⟨m,x::bs,?_,?_⟩
      · intro b hb';rcases List.mem_cons.mp hb' with rfl|ht;exact h;exact hb _ ht
      · exact (List.perm_middle.trans (he.cons x))

/-- Actual normalized coefficientwise convolution of two nonnegative-rooted
polynomials has no zero in the upper half-plane, including arbitrary zero roots. -/
theorem positive_product_stable {k:ℕ}{a b:RankTwo.A}(ha:Pos k a)(hb:Pos k b):
 Stable ((arrPoly (k+2) (prodA a b)).map ofRealHom) := by
  obtain ⟨r,hr,rfl⟩ := pos_as_list ha
  obtain ⟨s,hs,rfl⟩ := pos_as_list hb
  have hs' : ∀v∈List.ofFn s,0≤v := by
    intro v hv;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv;exact hs i
  obtain ⟨m,bs,hpos,harr⟩ := arrange (List.ofFn s) hs'
  let l := List.replicate m 0 ++ bs.map (fun t:ℝ=>(t:ℂ))
  have haL : l.Perm ((List.ofFn s).map (fun t:ℝ=>(t:ℂ))) := by
    simpa [l] using harr.map (fun t:ℝ=>(t:ℂ))
  have hlen : l.length=k+2 := by simpa using haL.length_eq
  have hq := (char_perm haL).trans (char_list s)
  have hdeg : ((arrPoly (k+2) (rooted r)).map ofRealHom).natDegree=m+bs.length := by
    rw [Polynomial.natDegree_map,arr_degree _ _ rfl]
    simpa [l] using hlen.symm
  intro z hz
  have hstable := zeros_positive_stable m bs hpos z hz _ (rooted_input_stable r) hdeg
  have hnonzero := hstable I (by simp)
  have hconst : (wp l z ((arrPoly (k+2) (rooted r)).map ofRealHom)).natDegree=0 := by
    have anyDegree (ls : List ℂ)(p:ℂ[X])(hd:p.natDegree≤ls.length):
        (wp ls z p).natDegree=0 := by
      induction ls generalizing p with
      | nil => simpa [wp] using hd
      | cons b ls ih =>
        apply ih; exact weighted_degree ls.length b z p (by simpa using hd)
    exact anyDegree _ _ (by simpa [l] using hdeg.le)
  have hev := congrArg (fun p:ℂ[X]=>p.eval I) (Polynomial.eq_C_of_natDegree_eq_zero hconst)
  have he0 := congrArg (fun p:ℂ[X]=>p.eval 0) (Polynomial.eq_C_of_natDegree_eq_zero hconst)
  have he : (wp l z ((arrPoly (k+2) (rooted r)).map ofRealHom)).eval 0 =
    (wp l z ((arrPoly (k+2) (rooted r)).map ofRealHom)).eval I := by
      simp only [eval_C] at he0 hev
      exact he0.trans hev.symm
  rw [←wp_arr (a:=rooted r) (b:=rooted s) l hlen hq z,he]
  exact hnonzero

#print axioms positive_product_stable
end
end FFCPolar
