import ACSKTwoPivots
namespace ACSKGraph
open ACSK Finset
noncomputable section

lemma mark_perm {T : Type*} (P : ACSK.Group T → Prop) {xs ys : List (ACSK.Group T)} (h : xs.Perm ys) :
    markedCount P xs = markedCount P ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [markedCount,ih]
  | swap a b l => simp [markedCount,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem v_probability_all_ties {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (hk : 3 ≤ k) (hq : q ≤ k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z ∈ starRecord k (uGS N q k P hN M))
    (hm : recordsGood (realMarked hN) (fun _ => firstOnly .v) z.1)
    {gs : List (ACSK.Group (V N P))} (hgs : gs.Perm (vGS hN M z.1)) (ho : gs.Pairwise (fun a b => a.weight≤b.weight)) :
    (1/(7*(k:ℝ)^2))^q ≤ prob (starRecord k gs)
      (recordsGood (realMarked hN) (fun _ => allP (fun x => x = bridgeV hN))) := by
  apply v_prefix_probability _ _ hk _ _ _ (fun g hg => actual_positive _ _ g (hgs.mem_iff.mp hg)) ho
  · have : (gs.map ACSK.Group.vertex).Nodup := by
      apply (hgs.map ACSK.Group.vertex).nodup_iff.mpr
      simp [vGS,grouped,List.map_map,Function.comp_def,neigh_uniq]
    exact List.pairwise_map.mp this
  · rw [total_perm hgs];exact actual_v_mass hN M hM (by omega) hq hz
  · rw [mark_perm _ hgs];exact v_count hN M (by omega) hq hz hm
  · intro g hg hmg
    obtain ⟨hw,hc,b,hb,hj,hbw⟩ := v_mark_property hN M (by omega) hz hm g (hgs.mem_iff.mp hg) hmg
    exact ⟨hw,hc,b,hgs.mem_iff.mpr hb,hj,hbw⟩

theorem v_degree_lower {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z ∈ starRecord k (uGS N q k P hN M)) :
    3*(k:ℝ) ≤ total (vGS hN M z.1) := by
  let G := postU hN M z.1
  let S := (neigh G .v).toFinset
  let A := univ.image (anchorV (P:=P) hN)
  have hw (i : Fin (3*k)) := (postU_anchor hN M hz i).1
  have hsub : A ⊆ S := by
    intro y hy;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    apply List.mem_toFinset.mpr
    exact (neigh_mem G .v _).2 (by change 0 < (postU hN M z.1).weight _ _;rw [hw];norm_num)
  have hsum : ∑ y∈A, G.weight .v y = 3*(k:ℝ) := by
    rw [Finset.sum_image]
    · simp [G,hw]
    · intro i _ j _ hij;simpa [anchorV,Fin.ext_iff] using hij
  have ht : total (vGS hN M z.1) = ∑ y∈S, G.weight .v y := by
    rw [List.sum_toFinset _ (neigh_uniq G .v)]
    simp [vGS,grouped,total,List.map_map,Function.comp_def,G]
  rw [ht,←hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ => ((neigh_mem G .v y).mp (List.mem_toFinset.mp hy)).le)

#print axioms v_probability_all_ties
#print axioms v_degree_lower
end
end ACSKGraph
