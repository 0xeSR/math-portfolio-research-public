import scripts.DefectActualSingleRootEnergy
import scripts.DefectActualBondGraphIdentity
/-! Clipped principal-minor entries suffice even if a physical minor on
an atypical root is very large. Clipping the *sum* costs only its finite
number of terms, not a power of the inverse height. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualStarMomentTransport Vu.DefectActualBondSelfEnergy Vu.DefectActualStarDirectedRecurrence
  Vu.DefectActualCavityPivot
namespace Vu.DefectActualTruncatedSelfEnergy
variable {N d:ℕ}
abbrev Graph:=Vu.DefectUniformGraphEndpoint.RegularGraph
theorem nonneg (x:ℂ):0≤trunc x:=le_min zero_le_one (sq_nonneg _)
theorem finite {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι→ℂ) (k:ℝ) (hk:1≤k) (hs:(s.card:ℝ)≤k):
    trunc (∑i∈s,f i)≤k*∑i∈s,trunc (f i):=by
  by_cases h:∀i∈s,‖f i‖^2≤1
  · have ho:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    have hsq:=sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun i=>‖f i‖)
    have he:=Finset.sum_congr (s₁:=s) rfl (fun i hi=>show trunc (f i)=‖f i‖^2 from min_eq_right (h i hi))
    rw [he]
    exact (min_le_right ..).trans (ho.trans (hsq.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg (fun i _=>sq_nonneg _)))))
  · push_neg at h
    obtain ⟨i,hi,ht⟩:=h
    have hw:=Finset.single_le_sum (f:=fun i=>trunc (f i)) (fun i _=>nonneg _) hi
    dsimp only at hw
    rw [show trunc (f i)=1 from min_eq_left ht.le] at hw
    exact (min_le_left ..).trans (by simpa only [one_mul] using mul_le_mul hk hw zero_le_one (by linarith))
theorem sub (x y:ℂ):trunc (x-y)≤2*(trunc x+trunc y):=by
  by_cases hx:‖x‖^2≤1
  · by_cases hy:‖y‖^2≤1
    · rw [show trunc x=‖x‖^2 from min_eq_right hx,show trunc y=‖y‖^2 from min_eq_right hy]
      exact (min_le_right ..).trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖x‖-‖y‖)]))
    · rw [show trunc y=1 from min_eq_left (le_of_not_ge hy)];exact (min_le_left ..).trans (by linarith [nonneg x])
  · rw [show trunc x=1 from min_eq_left (le_of_not_ge hx)];exact (min_le_left ..).trans (by linarith [nonneg y])
def entry (G:Graph N d) (z:ℂ) (u x y:Fin N):ℝ:=if x=y then 0 else trunc (minor (G.val.adjMatrix ℂ) z u x y)
theorem epos (G:Graph N d) (z:ℂ) (u x y:Fin N):0≤entry G z u x y:=by unfold entry;split <;> first | exact le_rfl | exact nonneg _
theorem id_energy (G:Graph N d) (z:ℂ) (u:Fin N):
    (∑x∈G.val.neighborFinset u,∑y∈G.val.neighborFinset u,entry G z u x y)=Vu.DefectActualSingleRootEnergy.energy G z u:=by
  have sw(f:Fin N→ℝ):(∑x∈G.val.neighborFinset u,f x)=∑x:G.val.neighborSet u,f x.val:=
    Finset.sum_subtype _ (fun x=>G.val.mem_neighborFinset u x) f
  rw [sw];simp_rw [sw]
  unfold Vu.DefectActualSingleRootEnergy.energy entry
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro y _
  simp only [Subtype.val_inj]
theorem off_sum (G:Graph N d) (hd:1≤d) (u v:Fin N) (z:ℂ):
    trunc (∑y∈pred G u v,∑x∈(pred G u v).erase y,minor (G.val.adjMatrix ℂ) z u x y)≤
      (d:ℝ)^2*Vu.DefectActualSingleRootEnergy.energy G z u:=by
  let L:=G.val.neighborFinset u
  let S:=pred G u v
  let f:=minor (G.val.adjMatrix ℂ) z u
  have hs:S⊆L:=Finset.erase_subset _ _
  have hc:(L.card:ℝ)=d:=by rw [SimpleGraph.card_neighborFinset_eq_degree,G.property.degree_eq]
  have hcS:(S.card:ℝ)≤d:=by rw [←hc]; exact_mod_cast Finset.card_le_card hs
  have hd':(1:ℝ)≤d:=by exact_mod_cast hd
  have per(y:Fin N):(∑x∈S.erase y,trunc (f x y))≤∑x∈L,entry G z u x y:=by
    have hw:=Finset.sum_congr (s₁:=S.erase y) rfl (fun x hx=>show trunc (f x y)=entry G z u x y from (if_neg (Finset.ne_of_mem_erase hx)).symm)
    rw [hw]
    exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans hs) (fun x _ _=>epos _ _ _ _ _)
  have cp(y:Fin N):trunc (∑x∈S.erase y,f x y)≤(d:ℝ)*∑x∈L,entry G z u x y:=by
    apply (finite (S.erase y) (fun x=>f x y) d hd' _).trans (mul_le_mul_of_nonneg_left (per y) (Nat.cast_nonneg _))
    exact (show ((S.erase y).card:ℝ)≤S.card by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)).trans hcS
  have hc1:=Finset.sum_le_sum (s:=S) (fun y _=>cp y)
  have hc2:=Finset.sum_le_sum_of_subset_of_nonneg hs (f:=fun y=>(d:ℝ)*∑x∈L,entry G z u x y) (fun y _ _=>mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun x _=>epos _ _ _ _ _)))
  have ht:trunc (∑y∈S,∑x∈S.erase y,f x y)≤(d:ℝ)*∑y∈L,(d:ℝ)*∑x∈L,entry G z u x y:=
    (finite S _ d hd' hcS).trans (mul_le_mul_of_nonneg_left (hc1.trans hc2) (Nat.cast_nonneg _))
  rw [←Finset.mul_sum,Finset.sum_comm,id_energy] at ht
  exact ht.trans_eq (by ring)
#print axioms finite
#print axioms sub
#print axioms id_energy
#print axioms off_sum
end Vu.DefectActualTruncatedSelfEnergy
