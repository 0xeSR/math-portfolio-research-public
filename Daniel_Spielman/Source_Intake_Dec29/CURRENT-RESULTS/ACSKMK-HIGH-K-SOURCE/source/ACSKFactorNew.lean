import ACSKForce
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

lemma sum_positive_row {T : Type*} [Fintype T] [DecidableEq T] (G : Graph T) (a : T)
    (hn : ∀y,0≤G.weight a y) : total (allGroups G a)=∑y,G.weight a y := by
  classical
  have h : total (allGroups G a)=∑y∈(neigh G a).toFinset,G.weight a y := by
    rw [List.sum_toFinset _ (neigh_uniq _ _)];simp [allGroups,grouped,total,List.map_map,Function.comp_def]
  rw [h]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hne
  have h' : ¬0<G.weight a x := fun hh=>hne (List.mem_toFinset.mpr ((neigh_mem _ _ _).mpr hh))
  exact le_antisymm (le_of_not_gt h') (hn x)

abbrev origG {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) :=
  rewGraph D (initialGraph N q k P hN M)
abbrev origDiag {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) (x : V N P) :=
  diagCol (origG (P:=P) hN M D) x x

lemma input_u_positive {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (D : ℕ) (hk : 0<k) :
    0<origDiag (P:=P) hN M D .u := by
  rw [origDiag,diagCol_pivot,sum_positive_row _ _ (fun y=>orig_nonneg hN M hM hk (rewirePair D _ y) (rewirePair D y _))]
  apply Finset.sum_pos' (fun x _=>orig_nonneg hN M hM hk (rewirePair D _ x) (rewirePair D x _))
  refine ⟨.v,mem_univ _,?_⟩
  change 0<(initialGraph N q k P hN M).weight .u .v
  rw [(u_v N q k P hN M).1];norm_num

lemma input_j_small {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (D : ℕ) (hk : 0<k)
    (hNM : (N:ℝ)*M≤weak k) :
    origDiag (P:=P) hN M D (bridgeV hN) ≤ 2*weak k := by
  rw [origDiag,diagCol_pivot,sum_positive_row _ _ (fun y=>orig_nonneg hN M hM hk (rewirePair D _ y) (rewirePair D y _))]
  exact (rew_input_j_energy (P:=P) hN M hM.le D).trans (by linarith)

def preDiag {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) (z w : List (ACSK.Group (V N P) × List (V N P))) : TwoDiag (V N P) :=
  ⟨postV hN M D z w,
    origDiag (P:=P) hN M D .u+diagCol (rewPostU hN M D z) .v .u,
    diagCol (origG (P:=P) hN M D) .u (bridgeV hN)+diagCol (rewPostU hN M D z) .v (bridgeV hN)⟩

lemma pre_anchor {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) (z w : List (ACSK.Group (V N P) × List (V N P))) :
    (preDiag hN M D z w).anchor=origDiag (P:=P) hN M D .u := by
  have h : inactive (rewPostU hN M D z) .u := updated_inactive _ _ _
  simp [preDiag,inactive_col_zero _ _ _ h]

lemma pre_inactive {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ)
    (z : List (ACSK.Group (V N P) × List (V N P))) {w : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hw : w∈starRecord k (vGS hN M z)) : inactive (postV hN M D z w.1) .u := by
  have he : allGroups (rewPostU hN M D z) .v=vGS hN M z := rew_v_groups _ _ _ _
  unfold postV
  rw [←he]
  exact inactive_preserved k (rewPostU hN M D z) .v .u (updated_inactive _ _ _) (by rwa [he])

abbrev afterLaw {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D n : ℕ)
    (choose : TwoDiag (V N P)→V N P)
    (zw : List (ACSK.Group (V N P) × List (V N P)) × List (ACSK.Group (V N P) × List (V N P))) :=
  bindL (stepDiag k .u (bridgeV hN) (bridgeV hN) (preDiag hN M D zw.1 zw.2))
    (finishDiag k .u (bridgeV hN) choose n)

abbrev Witness {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) (t : TwoDiag (V N P)) : Prop :=
  t.anchor=origDiag (P:=P) hN M D .u ∧ (q:ℝ)/13 * origDiag (P:=P) hN M D (bridgeV hN) ≤ t.tested

/-- Probability of the two concrete energy certificates after *arbitrary*
future SM2.3 pivots. No premise about good transitions or spectral error. -/
theorem new_factor_endpoint {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (D n : ℕ)
    (choose : TwoDiag (V N P)→V N P) (hk : 3≤k) (hq : q≤k) (hNM : (N:ℝ)*M≤weak k) :
    prefixBound k q ≤ prob (bindL (joint (P:=P) hN M) (afterLaw hN M D n choose)) (Witness hN M D) := by
  let J := joint (P:=P) hN M
  let F := afterLaw hN M D n choose
  let Pgood := fun zw:List (ACSK.Group (V N P) × List (V N P)) × List (ACSK.Group (V N P) × List (V N P)) =>
    (q:ℝ)/(6*(k:ℝ)) ≤ diagCol (postV hN M D zw.1 zw.2) (bridgeV hN) (bridgeV hN)
  have hj : good J := good_bind _ (starRecord_good _ _ (fun g hg=>(u_pos_copies hN M (by omega) g hg).1)) _
    (fun z _=>good_map _ (starRecord_good _ _ (actual_positive _ _)) _)
  have hf (zw) : good (F zw) := by
    dsimp only [F,afterLaw]; apply good_bind
    · unfold stepDiag;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
    · intro z _;exact finish_good _ _ _ _ _ _
  have hpre := joint_third_diag_probability (P:=P) hN M hM D hk hq
  have hmain := bind_lower J hj F (fun z _=>hf z.1) Pgood (Witness hN M D) 1 (by
    intro zw he hp
    have hsupp (t) (ht:t∈F zw.1) : Witness hN M D t.1 := by
      obtain ⟨z,hz,hs⟩:=List.mem_flatMap.mp he
      obtain ⟨b,hb,hh⟩:=List.mem_map.mp hs
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hb
      subst zw
      obtain ⟨jout,hjo,ht'⟩:=List.mem_flatMap.mp ht
      obtain ⟨last,hl,rfl⟩:=List.mem_map.mp ht'
      obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hjo
      dsimp only [Prod.fst,Prod.snd] at hr hl hp ⊢
      have hin := pre_inactive hN M D z.1 hw
      have hin' := inactive_preserved k (postV hN M D z.1 w.1) (bridgeV hN) .u hin hr
      have hh := finish_two_diags k .u (bridgeV hN) choose n _ hin' hl
      constructor
      · have hzero : diagCol (preDiag hN M D z.1 w.1).graph (bridgeV hN) .u=0 := inactive_col_zero _ _ _ hin
        simpa [hzero,pre_anchor] using hh.1
      · have ht0 : 0≤(preDiag hN M D z.1 w.1).tested := add_nonneg (diagCol_nonneg _ _ _) (diagCol_nonneg _ _ _)
        change (q:ℝ)/(6*(k:ℝ))≤diagCol (postV hN M D z.1 w.1) _ _ at hp
        have hscale := mul_le_mul_of_nonneg_left (input_j_small (P:=P) hN M hM D (by omega) hNM) (show 0≤(q:ℝ)/13 by positivity)
        have hka : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
        have hcalc : (q:ℝ)/13*(2*weak k)≤(q:ℝ)/(6*(k:ℝ)) := by
          unfold weak;field_simp;nlinarith [show 0≤(q:ℝ) by positivity]
        exact (hscale.trans (hcalc.trans hp)).trans ((le_add_of_nonneg_left ht0).trans hh.2)
    have hun : prob (F zw.1) (fun _=>True)=1 := by unfold prob;simp only [if_true];exact (hf _).2
    rw [←hun];apply prob_mono _ (hf _) _ _;intro t ht _;exact hsupp t ht)
  exact hpre.trans (by simpa [J,F,Pgood] using hmain)

#print axioms new_factor_endpoint
end
end ACSKGraph
