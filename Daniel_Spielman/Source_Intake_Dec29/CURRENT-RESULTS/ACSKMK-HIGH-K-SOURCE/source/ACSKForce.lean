import ACSKThirdEnergy
namespace ACSKGraph
open ACSK Finset
noncomputable section


abbrev degree {T : Type*} [Fintype T] [DecidableEq T] (G : Graph T) (p : T) := (neigh G p).toFinset.card

/-- Entrywise monotonicity only for pairs with neither endpoint a sampled
pivot. No new graph or spectral assumption. -/
def dominatesCore {N P : ℕ} (A B : Graph (V N P)) : Prop :=
  ∀ x y, x≠.u→y≠.u→x≠.v→y≠.v→A.weight x y≤B.weight x y

theorem postU_dominates {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) (hk : 0<k)
    {z : List (ACSK.Group (V N P) × List (V N P)) × ℝ} (hz : z∈starRecord k (uGS N q k P hN M)) :
    dominatesCore (rewGraph D (initialGraph N q k P hN M)) (rewPostU hN M D z.1) := by
  let gs := uGS N q k P hN M
  have hp : ∀ g∈gs,0≤g.weight := fun g hg=>(u_pos_copies hN M hk g hg).1.le
  have hn:=fills_nonneg k _ (starRecord_support k gs z hz) hp (total_nonneg gs hp)
  intro x y hx hy _ _
  simp only [rewPostU,rew_u_groups]
  exact update_monotone_away _ _ _ _ hx hy _ hn

theorem postV_dominates {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) (hk : 0<k)
    {z w : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z∈starRecord k (uGS N q k P hN M)) (hw : w∈starRecord k (vGS hN M z.1)) :
    dominatesCore (rewGraph D (initialGraph N q k P hN M)) (postV hN M D z.1 w.1) := by
  let gs := vGS hN M z.1
  have hp : ∀ g∈gs,0≤g.weight := fun g hg=>(actual_positive _ _ g hg).le
  have hn:=fills_nonneg k _ (starRecord_support k gs w hw) hp (total_nonneg gs hp)
  intro x y hxu hyu hxv hyv
  exact (postU_dominates hN M D hk hz x y hxu hyu hxv hyv).trans
    (update_monotone_away _ _ _ _ hxv hyv _ hn)

lemma ordinary_high {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (D : ℕ)
    (G : Graph (V N P)) (hg : dominatesCore (rewGraph D (initialGraph N q k P hN M)) G) :
    (∀ i, N-1≤degree G (.h i)) ∧ (∀ i : Fin N,i.val≠0→N-2≤degree G (.j i)) := by
  classical
  constructor
  · intro i
    let S := (univ.erase i).image (V.h (P:=P))
    have hS : S.card=N-1 := by
      rw [Finset.card_image_of_injective _ (by rintro a b h;exact V.h.inj h),Finset.card_erase_of_mem (mem_univ _)];simp
    rw [←hS]
    apply Finset.card_le_card
    intro y hy;obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hy
    have hne := (Finset.mem_erase.mp ht).1
    have h0 := hg (.h i) (.h t) (by simp) (by simp) (by simp) (by simp)
    have h1 : 0<(rewGraph D (initialGraph N q k P hN M)).weight (.h i) (.h t) := by
      change 0<(initialGraph N q k P hN M).weight (.h i) (.h t)
      rwa [orig_HH hN M i t (Ne.symm hne)]
    exact List.mem_toFinset.mpr ((neigh_mem _ _ _).mpr (h1.trans_le h0))
  · intro i hi
    let zero : Fin N := ⟨0,by omega⟩
    let B := (univ.erase zero).erase i
    let S := B.image (V.j (P:=P))
    have hi' : i≠zero := fun he=>hi (congrArg Fin.val he)
    have hS : S.card=N-2 := by
      rw [Finset.card_image_of_injective _ (by rintro a b h;exact V.j.inj h)]
      dsimp [B]
      rw [Finset.card_erase_of_mem (by simp [hi']),Finset.card_erase_of_mem (mem_univ _)]
      simp;omega
    rw [←hS]
    apply Finset.card_le_card
    intro y hy;obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hy
    have hne := (Finset.mem_erase.mp ht).1
    have ht0 : t.val≠0 := fun he => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext he)
    have h0 := hg (.j i) (.j t) (by simp) (by simp) (by simp) (by simp)
    have h1 : 0<(rewGraph D (initialGraph N q k P hN M)).weight (.j i) (.j t) := by
      simpa [rewGraph,rewirePair,hi,ht0,orig_JJ hN M i t (Ne.symm hne)] using hM
    exact List.mem_toFinset.mpr ((neigh_mem _ _ _).mpr (h1.trans_le h0))

lemma bridge_degree_lowbound {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (D : ℕ)
    (hD : D<N) (G : Graph (V N P)) (hg : dominatesCore (rewGraph D (initialGraph N q k P hN M)) G) :
    D≤degree G (bridgeV hN) := by
  let f (i : Fin D) := V.j (P:=P) (⟨i.val+1,by omega⟩ : Fin N)
  have hi : Function.Injective f := by intro a b h;simpa [f,Fin.ext_iff] using h
  rw [←show (univ.image f).card=D by rw [Finset.card_image_of_injective _ hi];simp]
  apply Finset.card_le_card
  intro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
  have h := hg (bridgeV hN) (f i) (by simp [bridgeV]) (by simp [f]) (by simp [bridgeV]) (by simp [f])
  apply List.mem_toFinset.mpr;apply (neigh_mem _ _ _).mpr
  apply lt_of_lt_of_le _ h
  rw [rew_bridge_row]
  change 0<(if 0 < i.val+1 ∧ i.val+1≤D then M else 0)
  simpa [show 0 < i.val+1 ∧ i.val+1≤D by omega] using hM

theorem third_forced {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (D : ℕ) (hk : 0<k)
    (hlarge : 2*(D+q+4*k+2)<N-2)
    {z w : List (ACSK.Group (V N P) × List (V N P)) × ℝ}
    (hz : z∈starRecord k (uGS N q k P hN M)) (hw : w∈starRecord k (vGS hN M z.1))
    (y : V N P) (hu : y≠.u) (hv : y≠.v) (hp : ∀t,y≠.pad t)
    (hchoice : degree (postV hN M D z.1 w.1) y≤2*degree (postV hN M D z.1 w.1) (bridgeV hN)) :
    y=bridgeV hN := by
  have hb : degree (postV hN M D z.1 w.1) (bridgeV hN)≤D+q+4*k+2 := third_degree_bound hN M D hz hw
  obtain ⟨hH,hJ⟩ := ordinary_high hN M hM D _ (postV_dominates hN M D hk hz hw)
  cases y with
  | u => contradiction
  | v => contradiction
  | h i => have h := hH i;omega
  | j i => by_contra h; have hi : i.val≠0 := fun he=>h (congrArg V.j (Fin.ext he));have hh:=hJ i hi;omega
  | pad i => exact False.elim (hp i rfl)

#print axioms third_forced
end
end ACSKGraph
