import ACSKDegree
import ACSKPostVCut
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

lemma update_monotone_away {T : Type*} [DecidableEq T] (G : Graph T) (p a b : T)
    (ha:a≠p) (hb:b≠p) (es : List (Fill T)) (hn : ∀e∈es,0≤e.weight) :
    G.weight a b≤(updated G p es).weight a b := by
  rw [(update_away _ _ _ _ _ ha hb).1]
  apply le_add_of_nonneg_right
  apply List.sum_nonneg
  intro u hu;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hu
  split_ifs <;> first |exact hn e he|exact le_rfl

lemma postU_nonneg {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (D : ℕ) (hk:0<k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z∈starRecord k (uGS N q k P hN M))
    (a b : V N P) : 0≤(rewPostU hN M D z.1).weight a b := by
  let gs := uGS N q k P hN M
  have hgp : ∀ g ∈ gs,0≤g.weight := fun g hg => (u_pos_copies hN M hk g hg).1.le
  have hn := fills_nonneg k _ (starRecord_support k gs z hz) hgp (total_nonneg gs hgp)
  simp only [rewPostU,rew_u_groups,updated]
  split_ifs
  · exact le_rfl
  · apply add_nonneg (orig_nonneg hN M hM hk (rewirePair D a b) (rewirePair D b a))
    apply List.sum_nonneg
    intro u hu;obtain ⟨e,he,rfl⟩:=List.mem_map.mp hu
    split_ifs <;> first |exact hn e he|exact le_rfl

/-- Aggregate lower bound on the actual cut of j in the rewired graph. -/
theorem third_diag_lower {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M)
    (D : ℕ) (hk : 3≤k) (hq : q≤k)
    {z w : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z∈starRecord k (uGS N q k P hN M)) (hw : w∈starRecord k (vGS hN M z.1))
    (hm : recordsGood (realMarked hN) (fun _ => firstOnly .v) z.1)
    (hm' : recordsGood (realMarked hN) (fun _ => allP (fun x => x=bridgeV hN)) w.1) :
    (q:ℝ)/(6*(k:ℝ)) ≤ diagCol (postV hN M D z.1 w.1) (bridgeV hN) (bridgeV hN) := by
  let G := postV hN M D z.1 w.1
  let a := excV N q k P hN
  let j : V N P := bridgeV hN
  let c : ℝ := 1/(6*(k:ℝ))
  have hc : 0<c := by
    have h:(0:ℝ)<k:=by exact_mod_cast (show 0<k by omega)
    dsimp [c];positivity
  have hl (i:Fin q) : c≤G.weight j (a i) := by
    have hf := actual_v_fill_lower hN M hM hk hq hz hw hm hm' i
    rw [fillW_comm] at hf
    rw [show G.weight j (a i)=(rewPostU hN M D z.1).weight j (a i)+
        fillW (recordFills k (total (vGS hN M z.1)) w.1) j (a i) by
      simp [G,postV,updated,j,a,excV,bridgeV]]
    exact le_add_of_nonneg_of_le (postU_nonneg hN M hM D (by omega) hz _ _) hf
  have hi : Function.Injective a := by
    intro i j h;simpa [a,excV,Fin.ext_iff] using h
  have hsub : (univ.image a) ⊆ (neigh G j).toFinset := by
    intro x hx;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr ((neigh_mem _ _ _).mpr (hc.trans_le (hl i)))
  rw [diagCol_pivot]
  change _ ≤ total (grouped G j (neigh G j))
  have hs : total (grouped G j (neigh G j)) = ∑ x∈(neigh G j).toFinset,G.weight j x := by
    rw [List.sum_toFinset _ (neigh_uniq _ _)];simp [total,grouped,List.map_map,Function.comp_def]
  rw [hs]
  calc
    _ = ∑ i:Fin q,c := by simp [c];ring
    _ ≤ ∑ i:Fin q,G.weight j (a i) := Finset.sum_le_sum (fun i _=>hl i)
    _ = ∑ x∈univ.image a,G.weight j x := (Finset.sum_image (fun i _ j _ h=>hi h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _=>((neigh_mem _ _ _).mp (List.mem_toFinset.mp hy)).le)

abbrev joint {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) :=
  bindL (starRecord k (uGS N q k P hN M)) (fun z=>mapL (starRecord k (vGS hN M z)) (fun w=>(z,w)))

theorem joint_third_diag_probability {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (D : ℕ)
    (hk : 3≤k) (hq : q≤k) :
    prefixBound k q ≤ prob (joint (P:=P) hN M) (fun zw =>
      (q:ℝ)/(6*(k:ℝ)) ≤ diagCol (postV hN M D zw.1 zw.2) (bridgeV hN) (bridgeV hN)) := by
  apply (actual_pair_probability (P:=P) hN M hM hk hq).trans
  apply prob_mono
  · exact good_bind _ (starRecord_good _ _ (fun g hg=>(u_pos_copies hN M (by omega) g hg).1)) _
      (fun z _=>good_map _ (starRecord_good _ _ (actual_positive _ _)) _)
  · rintro t ht hm
    obtain ⟨z,hz,hs⟩:=List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hs
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hb
    exact third_diag_lower hN M hM D hk hq hz hw hm.1 hm.2

#print axioms third_diag_lower
#print axioms joint_third_diag_probability
end
end ACSKGraph
