import DemandGraph

/-! Inverse map on arbitrary repair supports, including supports above
the number of arcs. The two maps preserve the optimum. -/
namespace Gilbert.DemandProjection
open Gilbert.DemandGraph Gilbert.Cut Gilbert.Glue SimpleGraph Finset
open scoped Classical

variable (D : Data)
noncomputable def basePart (S : Finset (Sym2 (W D))) := S.preimage (embed D) (embed D).injective.injOn

lemma base_size (S : Finset (Sym2 (W D))) : (basePart D S).card ≤ S.card := by
  rw [← card_map (embed D)]
  apply card_le_card
  intro e he
  obtain ⟨t,h,rfl⟩ := mem_map.mp he
  exact mem_preimage.mp h

lemma unused (S : Finset (Sym2 (W D))) (size : S.card ≤ m D) (i : Fin D.d) :
    ∃ j : Fin (m D+1), s((.inl (D.s i) : W D),.inr (i,j)) ∉ S ∧
      s((.inl (D.t i) : W D),.inr (i,j)) ∉ S := by
  by_contra! miss
  have ex : ∀ j : Fin (m D+1), ∃ x : V D, s((.inl x : W D),.inr (i,j)) ∈ S := by
    intro j
    by_cases h : s((.inl (D.s i) : W D),.inr (i,j)) ∈ S
    · exact ⟨_,h⟩
    · exact ⟨_,miss j h⟩
  choose x hit using ex
  let f := fun j => s((.inl (x j) : W D),.inr (i,j))
  have inj : Function.Injective f := by
    intro j k eq
    simp only [f,Sym2.eq_iff] at eq
    rcases eq with ⟨_,e⟩|⟨e,_⟩
    · exact congrArg Prod.snd (Sum.inr.inj e)
    · contradiction
  have l := card_le_card (show univ.image f ⊆ S from image_subset_iff.mpr (fun j _ => hit j))
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at l
  omega

lemma monotone_path (S : Finset (Sym2 (W D))) (d : W D → W D → ℝ) (pm : PM univ d)
    (h : ∀ x y, (graph D).Adj x y → s(x,y) ∉ S → d x y = money D s(x,y))
    {x y : V D} (walk : Reach D (basePart D S) x y) :
    d (.inl x) (.inl y) ≤ (y.val:ℝ) - x.val := by
  induction walk with
  | refl => rw [pm.zero _ (mem_univ _),sub_self]
  | @tail y z _ edge ih =>
    obtain ⟨a,l,out⟩ := edge
    change y.val < z.val at l
    have m : s((.inl y : W D),.inl z) ∉ S :=
      fun m => out (mem_preimage.mpr m)
    have e := h (.inl y) (.inl z) a m
    change d _ _ = ((cost D (.inl y) (.inl z) : ℤ) : ℝ) at e
    simp only [cost,rank,heavy,if_false,add_zero,abs_of_nonneg
      (show (0:ℤ) ≤ (z.val:ℤ) - y.val by omega)] at e
    push_cast at e
    have t := pm.tri (.inl x) (mem_univ _) (.inl y) (mem_univ _) (.inl z) (mem_univ _)
    linarith

theorem small_cut (S : Finset (Sym2 (W D))) (size : S.card ≤ m D)
    (mr : MRFeasible (graph D) (money D) S) : Multicut D (basePart D S) := by
  obtain ⟨sub,l,nn,f,ok⟩ := mr
  obtain ⟨d,pm,r⟩ := MetricBridge.extension _ _ nn ok
  have h : ∀ x y, (graph D).Adj x y → s(x,y) ∉ S → d x y = money D s(x,y) :=
    fun x y e m => (r _ _ e).trans (f _ e m)
  constructor
  · intro e he
    have k : embed D e ∈ S := mem_preimage.mp he
    have t := sub k
    induction e using Sym2.ind with
    | _ x y => exact t
  intro i walk
  have le := monotone_path D S d pm h walk
  obtain ⟨j,u,v⟩ := unused D S size i
  let z : W D := .inr (i,j)
  have a := h (.inl (D.s i)) z (Or.inl rfl) u
  have b := h (.inl (D.t i)) z (Or.inr rfl) v
  have val (x : V D) : money D s(.inl x,z) =
      (D.n:ℝ) - x.val + if x = D.s i then 1 else 0 := by
    change ((cost D (.inl x) z : ℤ) : ℝ) = _
    simp only [cost,z,rank,heavy,abs_of_nonneg (show (0:ℤ) ≤ (D.n:ℤ) - x.val by omega)]
    split <;> push_cast <;> ring
  rw [val,if_pos rfl] at a
  rw [val,if_neg (D.lt i).ne.symm] at b
  have t := pm.tri (.inl (D.s i)) (mem_univ _) (.inl (D.t i)) (mem_univ _) z (mem_univ _)
  linarith

lemma all_cut : Multicut D D.base.edgeFinset := by
  refine ⟨fun e h => mem_edgeFinset.mp h,?_⟩
  intro i h
  have same : ∀ x y, Reach D D.base.edgeFinset x y → x = y := by
    intro x y t
    cases t with
    | refl => rfl
    | tail _ e => exact (e.2.2 (mem_edgeFinset.mpr e.1)).elim
  exact (D.lt i).ne (same _ _ h)

noncomputable def project (S : Finset (Sym2 (W D))) :=
  if S.card ≤ m D then basePart D S else D.base.edgeFinset

theorem projection (S : Finset (Sym2 (W D))) (mr : MRFeasible (graph D) (money D) S) :
    Multicut D (project D S) ∧ (project D S).card ≤ S.card := by
  unfold project
  split
  · exact ⟨small_cut D S (by assumption) mr,base_size D S⟩
  · exact ⟨all_cut D,(not_le.mp (by assumption : ¬ S.card ≤ m D)).le⟩

theorem reduction (k : ℕ) :
    (∀ x y, (graph D).Adj x y → 1 ≤ weight D s(x,y)) ∧
    (∀ x y, ∀ p : (graph D).Walk x y, Q5.wt (weight D) p < weight D s(x,y) →
      weight D s(x,y) - Q5.wt (weight D) p = 1) ∧
    Fintype.card (W D) = D.n + D.d * (m D + 1) ∧
    ∀ io, (∃ F, F.card ≤ k ∧ Multicut D F) ↔
      PositiveReduction.Positive (graph D) (money D) k io := by
  refine ⟨positive D,fun _ _ p => unit_deficit D p,by simp [W,V,DemandGraph.Copy],?_⟩
  intro io
  constructor
  · rintro ⟨F,l,cut⟩
    obtain ⟨sub,r,nonneg,inc,eq,ok⟩ := repair_of_cut D F cut
    let price := fun e => max 1 (r e)
    have good : Cut.Consistent (graph D) price := by
      obtain ⟨d,pm,read⟩ := MetricBridge.extension _ _ nonneg ok
      apply MetricBridge.restrict_pm _ _ _ (MetricBridge.floor_metric _ d pm).1
      intro x y a
      unfold price
      rw [MetricBridge.floorOne,if_neg a.ne,read _ _ a]
    refine ⟨F.map (embed D),by rwa [card_map],sub,price,fun _ => one_pos.trans_le (le_max_left _ _),
      good,?_,fun _ e a => (inc _ a).trans (le_max_right _ _)⟩
    intro e a m
    have low : 1 ≤ money D e := by
      induction e using Sym2.ind with
      | _ x y => unfold money; exact_mod_cast positive D x y a
    unfold price
    rw [eq _ a m,max_eq_right low]
  · rintro ⟨S,b,s,l,p,c,f,_⟩
    obtain ⟨h,k⟩ := projection D S ⟨s,l,fun e => (p e).le,f,c⟩
    exact ⟨_,k.trans b,h⟩

end Gilbert.DemandProjection
#print axioms Gilbert.DemandProjection.reduction
