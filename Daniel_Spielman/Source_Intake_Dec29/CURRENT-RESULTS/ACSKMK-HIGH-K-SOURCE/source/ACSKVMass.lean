import ACSKVGroups
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

lemma fills_nonneg {T : Type*} (k : ℕ) (d : ℝ) {gs : List (ACSK.Group T)} {zs : List (ACSK.Group T × List T)}
    (hr : ValidRecord k gs zs) (hp : ∀g∈gs, 0≤g.weight) (hd : 0≤d) :
    ∀ e ∈ recordFills k d zs, 0≤e.weight := by
  induction hr with
  | nil => simp [recordFills]
  | last g => simp [recordFills]
  | cons g h tl ys ts _ _ hv ih =>
    rw [recordFills_cons hv]
    intro e he
    rcases List.mem_append.mp he with he|he
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      change 0 ≤ g.weight / _ * total (h::tl) / d
      exact div_nonneg (mul_nonneg (div_nonneg (hp g (by simp)) (by positivity)) (total_nonneg _ (fun z hz => hp z (by simp [hz])))) hd
    · exact ih (fun z hz => hp z (by simp [hz])) e he

lemma fill_incidence_le {T : Type*} [DecidableEq T] [Fintype T] (v : T) (es : List (Fill T))
    (hn : ∀ e∈es,0≤e.weight) :
    ∑ y, fillW es v y ≤ (es.map Fill.weight).sum := by
  induction es with
  | nil => simp [fillW]
  | cons e es ih =>
    have h : 0≤e.weight := hn e (by simp)
    have hi := ih (fun a ha => hn a (by simp [ha]))
    have hd (y:T) : fillW (e::es) v y =
      (if e.src=v ∧ e.dst=y ∨ e.src=y ∧ e.dst=v then e.weight else 0)+fillW es v y := by simp [fillW]
    simp only [hd,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    apply add_le_add _ hi
    by_cases hs : e.src = v
    · by_cases ht : e.dst = v
      · simp [hs,ht]
      · simp [hs,ht]
    · by_cases ht : e.dst = v
      · simp [hs,ht]
      · simp [hs,ht,h]

lemma clique_h_misses_v {N P : ℕ} (e : Sym2 (Fin N)) (y : V N P) :
    Sym2.map V.h e ≠ s(V.v,y) := by induction e using Sym2.ind with | _ i j => simp [Sym2.eq_iff]
lemma clique_j_misses_v {N P : ℕ} (e : Sym2 (Fin N)) (y : V N P) :
    Sym2.map V.j e ≠ s(V.v,y) := by induction e using Sym2.ind with | _ i j => simp [Sym2.eq_iff]

lemma original_row_no_u {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) :
    (∑ y, if y = V.u then 0 else (initialGraph N q k P hN M).weight V.v y) =
       3*(k:ℝ) + (101/100:ℝ)/k := by
  classical
  have hs (y : V N P) :
      (if y = V.u then 0 else (initialGraph N q k P hN M).weight V.v y) =
      (∑ t : Fin (3*k), if anchorV hN t = y then (1:ℝ) else 0) +
        (if bridgeV hN = y then (101/100:ℝ)/k else 0) := by
    by_cases hy : y = .u
    · subst y;simp [anchorV,bridgeV]
    · simp [initialGraph,pairWeight,Fintype.sum_sum_type,weight,endpoint,hy,
          clique_h_misses_v,clique_j_misses_v, Sym2.eq_iff,anchorV,bridgeV,Ne.symm hy]
      congr 1
      symm
      exact Finset.sum_boole (R:=ℝ) (fun t : Fin (3*k) => anchorV hN t = y) univ
  simp_rw [hs]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp

lemma u_pos_copies {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hk : 0<k) :
    ∀ g ∈ uGS N q k P hN M, 0<g.weight ∧ 0<copies k g := by
  intro g hg
  rw [uGS,grouped_u_exact] at hg
  simp at hg
  rcases hg with (⟨i,rfl⟩|rfl|⟨i,rfl⟩) <;> simp [copies,hk]

lemma u_mass {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) :
    total (uGS N q k P hN M) = (q:ℝ)+2*((k:ℝ)+1) := by
  have he : uGS N q k P hN M = (List.finRange q).map (excG hN) ++ baseTail hN := grouped_u_exact N q k P hN M
  simp [he,tail_total]

theorem actual_v_mass {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0 < M) (hk : 2 ≤ k) (hq : q ≤ k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z ∈ starRecord k (uGS N q k P hN M)) :
    total (vGS hN M z.1) ≤ 6*(k:ℝ)+3 := by
  let gs := uGS N q k P hN M
  let G := postU hN M z.1
  let E := recordFills k (total gs) z.1
  let S := (neigh G .v).toFinset
  have ho := original_row_no_u hN (P:=P) M
  have hr := starRecord_support k gs z hz
  have hp := u_pos_copies (P:=P) hN M (by omega : 0<k)
  have hd := u_mass (P:=P) hN M
  have hd0 : 0 < total gs := by dsimp [gs];rw [hd];positivity
  have hnon := fills_nonneg k (total gs) hr (fun g hg => (hp g hg).1.le) hd0.le
  have hf := fill_incidence_le (.v : V N P) E hnon
  have he := validRecord_fill_total k (total gs) gs z.1 hr (fun g hg => (hp g hg).1.le) (fun g hg => (hp g hg).2) hd0 le_rfl
  have hfn (y : V N P) : 0 ≤ fillW E .v y := by
    apply List.sum_nonneg
    intro t ht;obtain ⟨e,hem,rfl⟩ := List.mem_map.mp ht
    split_ifs <;> first | exact hnon e hem | exact le_rfl
  have hwn (y : V N P) : 0 ≤ (initialGraph N q k P hN M).weight .v y := by
    simp only [initialGraph,pairWeight]
    apply Finset.sum_nonneg
    intro e _
    split_ifs <;> first | exact (weight_pos N q k P M hM (by omega) e).le | exact le_rfl
  have hrow (y : V N P) : G.weight .v y ≤
      (if y=V.u then 0 else (initialGraph N q k P hN M).weight .v y) + fillW E .v y := by
    by_cases hy : y=V.u <;> simp [G,postU,updated,hy,E,gs,hfn] at *
  have htotal : total (vGS hN M z.1) = ∑ y ∈ S, G.weight .v y := by
    rw [List.sum_toFinset _ (neigh_uniq G .v)]
    simp [vGS,grouped,total,List.map_map,Function.comp_def,G]
  rw [htotal]
  calc
    _ ≤ ∑ y∈S, ((if y=V.u then 0 else (initialGraph N q k P hN M).weight .v y) + fillW E .v y) := Finset.sum_le_sum fun y _ => hrow y
    _ ≤ ∑ y, ((if y=V.u then 0 else (initialGraph N q k P hN M).weight .v y) + fillW E .v y) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro y _ _;apply add_nonneg _ (hfn y);split_ifs <;> first | exact hwn _ | exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,ho]
      have ha : (101/100:ℝ)/k ≤ 1 := by
        have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
        apply (div_le_one₀ (by linarith)).2;linarith
      have hq' : (q:ℝ) ≤ k := by exact_mod_cast hq
      change (E.map Fill.weight).sum ≤ total (uGS N q k P hN M) at he
      rw [hd] at he
      linarith

theorem actual_v_mark_probability {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (hk : 3 ≤ k) (hq : q ≤ k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z ∈ starRecord k (uGS N q k P hN M))
    (hm : recordsGood (realMarked hN) (fun _ => firstOnly .v) z.1) :
    (1/(7*(k:ℝ)^2))^q ≤ prob (starRecord k (vGS hN M z.1))
      (recordsGood (realMarked hN) (fun _ => allP (fun x => x = bridgeV hN))) :=
  v_prefix_probability k q hk _ _ _ (actual_positive _ _) (actual_order _ _) (actual_uniq _ _)
    (actual_v_mass hN M hM (by omega) hq hz) (v_count hN M (by omega) hq hz hm)
    (v_mark_property hN M (by omega) hz hm)

#print axioms actual_v_mass
#print axioms actual_v_mark_probability
end
end ACSKGraph
