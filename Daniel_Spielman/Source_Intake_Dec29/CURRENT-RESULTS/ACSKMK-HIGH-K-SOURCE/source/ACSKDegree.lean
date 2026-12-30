import ACSKRewireRows
import ACSKVMass
import ACSKCoordinate
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def vAllowed {N q k P : ℕ} (hN : q+4*k<N) : Finset (V N P) :=
  insert .v (insert (bridgeV hN) (univ.image (fun i : Fin (q+4*k) => V.h (P:=P) (⟨i.val,by omega⟩ : Fin N))))

lemma vAllowed_card {N q k P : ℕ} (hN : q+4*k<N) : (vAllowed (P:=P) hN).card ≤ q+4*k+2 := by
  unfold vAllowed
  apply (Finset.card_insert_le _ _).trans
  have hh := Finset.card_insert_le (bridgeV (P:=P) hN)
    (univ.image (fun i : Fin (q+4*k) => V.h (P:=P) (⟨i.val,by omega⟩ : Fin N)))
  have h := Finset.card_image_le (s:=univ) (f:=(fun i : Fin (q+4*k) => V.h (P:=P) (⟨i.val,by omega⟩ : Fin N)))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  omega

lemma allowedH {N q k P : ℕ} (hN : q+4*k<N) (i : Fin N) (hi : i.val<q+4*k) :
    V.h (P:=P) i∈vAllowed hN := by
  simp only [vAllowed,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  exact Or.inr (Or.inr ⟨⟨i.val,hi⟩,rfl⟩)

lemma un_subset {N q k P : ℕ} (hN : q+4*k<N) {y : V N P}
    (h : y∈uNeighbors N q k P hN) : y∈vAllowed hN := by
  simp [uNeighbors] at h
  rcases h with (⟨i,rfl⟩|rfl|⟨i,rfl⟩)
  · exact allowedH _ _ (by change i.val<_;omega)
  · simp [vAllowed]
  · exact allowedH _ _ (by change q+i.val<_;have := i.isLt;omega)

lemma orig_v_allowed {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (y : V N P)
    (hy : y∉vAllowed hN) (hyu : y≠.u) :
    (initialGraph N q k P hN M).weight .v y=0 := by
  simp only [initialGraph]
  apply pairWeight_nonedge
  intro e he
  rcases e with e|e|e|e|e|e|e|e
  · exact clique_h_misses_v e.1 y he
  · exact clique_j_misses_v e.1 y he
  · simp [endpoint,Sym2.eq_iff] at he
  · simp [endpoint,Sym2.eq_iff] at he
  · simp [endpoint,Sym2.eq_iff] at he
    exact hyu he.symm
  · simp [endpoint,Sym2.eq_iff] at he
    subst y;apply hy;apply allowedH;change q+k+e.val < _;have := e.isLt;omega
  · simp [endpoint,Sym2.eq_iff] at he
    subst y;apply hy;simp [vAllowed,bridgeV]
  · simp [endpoint,Sym2.eq_iff] at he

lemma v_neigh_subset {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z∈starRecord k (uGS N q k P hN M)) :
    (neigh (postU hN M z.1) .v).toFinset⊆vAllowed hN := by
  intro y hy
  have hp := (neigh_mem _ _ _).mp (List.mem_toFinset.mp hy)
  by_contra h
  by_cases hyu : y=.u
  · subst y; simp [postU,updated] at hp
  have hmu : ∀ g∈uGS N q k P hN M,g.vertex≠y := by
    rintro g hg he; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact h (he ▸ un_subset hN hx)
  have hf := (recordFills_missing_pair k (total (uGS N q k P hN M)) y .v (starRecord_support k _ z hz) hmu).2
  rw [fillW_comm] at hf
  simp only [postU,updated] at hp
  rw [if_neg (by simp [hyu]),orig_v_allowed hN M y h hyu,hf] at hp
  linarith

def jOld {N P : ℕ} (D : ℕ) : Finset (V N P) :=
  (univ.filter (fun i : Fin N=>0 < i.val ∧ i.val≤D)).image V.j

lemma jOld_card {N P : ℕ} (D : ℕ) : (jOld (N:=N) (P:=P) D).card ≤ D := by
  classical
  apply Finset.card_image_le.trans
  let S := (univ.filter (fun i : Fin N => 0 < i.val ∧ i.val≤D))
  have hh : S.card ≤ (univ.filter (fun n : Fin (D+1) => 0 < n.val)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin N => (⟨min i.val D, by omega⟩ : Fin (D+1)))
    · intro a ha
      simp [S] at ha
      apply Finset.mem_filter.mpr;exact ⟨mem_univ _, by change 0 < min a.val D; rw [Nat.min_eq_left ha.2];exact ha.1⟩
    · intro a ha b hb he
      simp [S] at ha hb
      apply Fin.ext
      have h := congrArg Fin.val he
      simp only [Nat.min_eq_left ha.2,Nat.min_eq_left hb.2] at h;exact h
  apply hh.trans
  have he : (univ.filter (fun n : Fin (D+1) => 0 < n.val))=univ.erase 0 := by
    ext n
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    constructor
    · rintro h rfl;exact (Nat.lt_irrefl 0 h)
    · intro hn; by_contra hh;apply hn;apply Fin.ext;change n.val=0;omega
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

def postV {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ)
    (z w : List (ACSK.Group (V N P) × List (V N P))) : Graph (V N P) :=
  updated (rewPostU hN M D z) .v (recordFills k (total (vGS hN M z)) w)

theorem postV_j_support {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ)
    {z w : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z∈starRecord k (uGS N q k P hN M)) (hw : w∈starRecord k (vGS hN M z.1)) :
    (neigh (postV hN M D z.1 w.1) (bridgeV hN)).toFinset⊆jOld D ∪ vAllowed hN := by
  intro y hy
  have hp := (neigh_mem _ _ _).mp (List.mem_toFinset.mp hy)
  by_contra h
  simp only [Finset.mem_union,not_or] at h
  have hu : ∀g∈uGS N q k P hN M,g.vertex≠y := by
    rintro g hg he;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg;exact h.2 (he ▸ un_subset hN hx)
  have hv : ∀g∈vGS hN M z.1,g.vertex≠y := by
    rintro g hg he;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact h.2 (he ▸ v_neigh_subset hN M hz (List.mem_toFinset.mpr hx))
  have f1 := (recordFills_missing_pair k (total (uGS N q k P hN M)) y (bridgeV hN) (starRecord_support k _ z hz) hu).2
  have f2 := (recordFills_missing_pair k (total (vGS hN M z.1)) y (bridgeV hN) (starRecord_support k _ w hw) hv).2
  rw [fillW_comm] at f1 f2
  have h0 : (rewGraph D (initialGraph N q k P hN M)).weight (bridgeV hN) y=0 := by
    rw [rew_bridge_row]
    cases y with
    | u | h | pad => rfl
    | v => exact False.elim (h.2 (by simp [vAllowed]))
    | j i =>
      change (if 0 < i.val ∧ i.val≤D then M else 0)=0
      rw [if_neg];intro hi;apply h.1
      exact Finset.mem_image.mpr ⟨i, by simpa using hi,rfl⟩
  simp [postV,rewPostU,rew_u_groups,updated,f1,f2,h0] at hp

theorem third_degree_bound {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ)
    {z w : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z∈starRecord k (uGS N q k P hN M)) (hw : w∈starRecord k (vGS hN M z.1)) :
    (neigh (postV hN M D z.1 w.1) (bridgeV hN)).toFinset.card≤D+q+4*k+2 := by
  have hb := Finset.card_le_card (postV_j_support hN M D hz hw)
  have hu := Finset.card_union_le (jOld (N:=N) (P:=P) D) (vAllowed hN)
  have h1:=jOld_card (N:=N) (P:=P) D
  have h2:=vAllowed_card (P:=P) hN
  omega

#print axioms v_neigh_subset
#print axioms third_degree_bound
end
end ACSKGraph
