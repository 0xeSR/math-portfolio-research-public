import ACSKPostU

namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def neigh {T : Type*} [Fintype T] (G : Graph T) (x : T) : List T :=
  (univ.filter (fun y => 0 < G.weight x y)).toList.mergeSort (fun i j => decide (G.weight x i ≤ G.weight x j))

lemma neigh_mem {T : Type*} [Fintype T] (G : Graph T) (x y : T) :
    y ∈ neigh G x ↔ 0 < G.weight x y := by simp [neigh]

lemma neigh_uniq {T : Type*} [Fintype T] (G : Graph T) (x : T) :
    (neigh G x).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

lemma actual_order {T : Type*} [Fintype T] (G : Graph T) (x : T) :
    (grouped G x (neigh G x)).Pairwise (fun a b => a.weight ≤ b.weight) := by
  rw [grouped,List.pairwise_map]
  let cmp (i j : T) := decide (G.weight x i ≤ G.weight x j)
  have ht : ∀ i j l, cmp i j → cmp j l → cmp i l := by
    intro i j l;simp [cmp];exact le_trans
  have hc : ∀ i j, cmp i j || cmp j i := by intro i j;simp [cmp,le_total]
  simpa [neigh,cmp] using List.pairwise_mergeSort ht hc ((univ.filter (fun y => 0 < G.weight x y)).toList)

lemma actual_uniq {T : Type*} [Fintype T] (G : Graph T) (x : T) :
    (grouped G x (neigh G x)).Pairwise (fun a b => a.vertex ≠ b.vertex) := by
  rw [grouped,List.pairwise_map];exact neigh_uniq G x

lemma actual_positive {T : Type*} [Fintype T] (G : Graph T) (x : T) :
    ∀ g ∈ grouped G x (neigh G x), 0 < g.weight := by
  rintro g hg;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg;exact (neigh_mem G x y).mp hy

abbrev vGS {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (z : List (ACSK.Group (V N P) × List (V N P))) :=
  grouped (postU hN M z) .v (neigh (postU hN M z) .v)

theorem v_mark_property {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hk : 2 ≤ k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z ∈ starRecord k (uGS N q k P hN M))
    (hm : recordsGood (realMarked hN) (fun _ => firstOnly .v) z.1) :
    ∀ g ∈ vGS hN M z.1, realMarked hN g →
      g.weight < weak k ∧ g.multiplicity = 1 ∧
      ∃ b ∈ vGS hN M z.1, b.vertex = bridgeV hN ∧ b.weight = weak k := by
  rintro g hg
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  rintro ⟨i,he⟩
  change x = excV N q k P hN i at he
  subst x
  have hh := actual_exceptional_singletons hN M hk hz hm i
  obtain ⟨hw,hc⟩ := postU_bridge hN M hz
  have hpos : 0 < weak k := by have : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
                               unfold weak;positivity
  refine ⟨hh.2.2,hh.1,_,List.mem_map.mpr ⟨bridgeV hN,(neigh_mem _ _ _).mpr (hw ▸ hpos),rfl⟩,rfl,hw⟩

lemma count_as_filter {T : Type*} (G : Graph T) (x : T) (f : T → Prop) (l : List T) :
    markedCount (fun g => f g.vertex) (grouped G x l) = (l.filter (fun y => decide (f y))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : f a <;> simp [grouped,markedCount,ha,List.filter_cons,ih,← Nat.succ_eq_add_one,Nat.add_comm] at *

theorem v_count {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hk : 2 ≤ k) (hq : q ≤ k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z ∈ starRecord k (uGS N q k P hN M))
    (hm : recordsGood (realMarked hN) (fun _ => firstOnly .v) z.1) :
    markedCount (realMarked hN) (vGS hN M z.1) = q := by
  let G := postU hN M z.1
  let f (y : V N P) := ∃ i : Fin q, y = excV N q k P hN i
  change markedCount (fun g => f g.vertex) (grouped G .v (neigh G .v)) = _
  rw [count_as_filter,← List.toFinset_card_of_nodup ((neigh_uniq G .v).filter _)]
  have he : ((neigh G .v).filter (fun y => decide (f y))).toFinset = univ.image (excV N q k P hN) := by
    ext y
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,i,rfl⟩;exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨(neigh_mem G .v _).2 ?_, i,rfl⟩
      have h := (actual_exceptional_singletons hN M hk hz hm i).2.1
      have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
      have hq' : (q:ℝ) ≤ k := by exact_mod_cast hq
      have hr : (q:ℝ)/(2*(k:ℝ)) < 1 := (div_lt_one₀ (by positivity)).2 (by linarith)
      exact lt_of_lt_of_le (div_pos (by linarith) hk0) h
  calc
    _ = (univ.image (excV N q k P hN)).card := by convert congrArg Finset.card he using 1 <;> congr 1 <;> ext y <;> simp
    _ = q := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij;simpa [excV,Fin.ext_iff] using hij

#print axioms v_mark_property
#print axioms v_count
end
end ACSKGraph
