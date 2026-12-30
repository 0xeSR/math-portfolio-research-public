import PositiveClosure
open Polynomial Finset Complex RankTwo
namespace FFCPolar
noncomputable section
variable {ι:Type*} [DecidableEq ι]
def strand (r:ι→ℝ)(S:Finset ι):ℂ[X] := ∏i∈S,(X-Polynomial.C (r i:ℂ))

theorem weighted_strand (r:ι→ℝ)(S:Finset ι)(b z:ℝ)(hs:S.Nonempty):
  weighted S.card (b:ℂ) (z:ℂ) (strand r S) =
   ∑i∈S,Polynomial.C (((z-b*r i)/(S.card:ℝ):ℝ):ℂ)*strand r (S.erase i) := by
  let n:ℂ:=S.card
  have hn : n≠0 := by dsimp [n];exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have he (i:ι)(hi:i∈S) : strand r (S.erase i)*(X-Polynomial.C (r i:ℂ))=strand r S :=
    prod_erase_mul S _ hi
  have hd : (strand r S).derivative=∑i∈S,strand r (S.erase i) := by
    simp [strand,derivative_prod_finset]
  have hsum : (∑i∈S,Polynomial.C ((b:ℂ)/n)*strand r S) = Polynomial.C (b:ℂ)*strand r S := by
    simp only [sum_const,nsmul_eq_mul]
    have hc : (S.card:ℂ[X])=Polynomial.C n := by simp [n]
    rw [hc,←mul_assoc,←map_mul];field_simp [hn]
  rw [weighted,hd,←hsum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i hi
  rw [←he i hi]
  change Polynomial.C ((b:ℂ)/n)*(strand r (S.erase i)*(X-Polynomial.C (r i:ℂ)))+
    Polynomial.C n⁻¹*(Polynomial.C (z:ℂ)-Polynomial.C (b:ℂ)*X)*strand r (S.erase i)=_
  simp only [Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
    div_eq_mul_inv,map_mul,map_sub]
  change _=(Polynomial.C (z:ℂ)-Polynomial.C (b:ℂ)*Polynomial.C (r i:ℂ))*Polynomial.C n⁻¹*strand r (S.erase i)
  ring

/-- The exact weighted-slot operator is positive beyond every product of input roots.
No matching identity or separate maximal-root theorem is assumed. -/
theorem wp_strand_pos (r:ι→ℝ)(z:ℝ)(bs:List ℝ)(S:Finset ι)(hsize:S.card=bs.length)
    (hz:∀b∈bs,∀i∈S,b*r i<z):
    0 < ((wp (bs.map (fun b:ℝ=>(b:ℂ))) z (strand r S)).eval 0).re := by
  induction bs generalizing S with
  | nil =>
    have hs:S=∅ := Finset.card_eq_zero.mp (by simpa using hsize)
    simp [hs,wp,strand]
  | cons b bs ih =>
    have he : S.card=bs.length+1 := hsize
    have hne : S.Nonempty := card_pos.mp (by omega)
    simp only [List.map_cons,wp,List.length_map]
    rw [←he,weighted_strand r S b z hne,wp_sum,eval_finset_sum,Complex.re_sum]
    apply Finset.sum_pos (s:=S) _ hne
    intro i hi
    have hci : 0<(z-b*r i)/(S.card:ℝ) := div_pos (sub_pos.mpr (hz b List.mem_cons_self i hi))
      (by exact_mod_cast card_pos.mpr hne)
    have hsi:(S.erase i).card=bs.length := by rw [card_erase_of_mem hi];omega
    have hp:=ih (S.erase i) hsi (fun v hv j hj=>hz v (List.mem_cons_of_mem _ hv) j (mem_of_mem_erase hj))
    rw [wp_mul_C,eval_mul,eval_C,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos hci hp

theorem prod_strict_above {k:ℕ}(r s:Fin (k+2)→ℝ)(z:ℝ)(h:∀i j,s i*r j<z):
  0 < fromCoeffs (k+2) (prodA (rooted r) (rooted s)) z := by
  let bs:=(List.ofFn s).map (fun x:ℝ=>(x:ℂ))
  have he:=wp_arr (a:=rooted r) (b:=rooted s) bs (by simp [bs]) (char_list s) (z:ℂ)
  have hh:(arrPoly (k+2) (rooted r)).map ofRealHom=strand r univ := by
    simp only [arr_roots_prod,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      ofRealHom_eq_coe,strand]
  have hp:=wp_strand_pos r z (List.ofFn s) univ (by simp) (by
    intro b hb j _;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hb;exact h i j)
  rw [←hh] at hp
  change 0 < ((wp bs (z:ℂ) ((arrPoly (k+2) (rooted r)).map ofRealHom)).eval 0).re at hp
  rw [he, ←eval₂_eq_eval_map,show (z:ℂ)=ofRealHom z from rfl,eval₂_at_apply, ofRealHom_eq_coe, Complex.ofReal_re,eval_arrPoly] at hp
  exact hp
#print axioms prod_strict_above
end
end FFCPolar
