import Applications

/-! From actual geodesic path systems to both expectation bounds used in Q6. -/
namespace Gilbert.TriangleMeans
open Gilbert.Fat Gilbert.Applications Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (Q : PathSystem G)

noncomputable def value (P : ℕ → V → V → V → Prop) (p : V × V × V) : ℝ :=
  (sInf {d : ℕ | P d p.1 p.2.1 p.2.2} : ℕ)

noncomputable def mean (P : ℕ → V → V → V → Prop) : ℝ :=
  (∑ p, value P p) / Fintype.card (V × V × V)

omit [Fintype V] in
lemma first (x y : V) : x ∈ Q.side x y := mem_image.mpr ⟨0,by simp,Q.start x y⟩
omit [Fintype V] in
lemma last (x y : V) : y ∈ Q.side x y := mem_image.mpr ⟨G.dist x y,by simp,Q.stop x y⟩

lemma half_side (x y z : V) {B : ℕ} (h : G.dist x y ≤ B) :
    ∀ v ∈ Q.side x y, ∃ u ∈ Q.side y z ∪ Q.side z x, G.dist v u ≤ B/2 := by
  intro v hv
  have e := side_split Q hv
  by_cases k : G.dist v y ≤ B/2
  · exact ⟨y,mem_union_left _ (first Q y z),k⟩
  · exact ⟨x,mem_union_right _ (last Q z x),by rw [SimpleGraph.dist_comm]; omega⟩

lemma half (x y z : V) {B : ℕ} (a : G.dist x y ≤ B) (b : G.dist y z ≤ B)
    (c : G.dist z x ≤ B) : SlimLE Q (B/2) x y z :=
  ⟨half_side Q x y z a,half_side Q y z x b,half_side Q z x y c⟩

lemma half_real (x y z : V) {B : ℕ} (a : G.dist x y ≤ B) (b : G.dist y z ≤ B)
    (c : G.dist z x ≤ B) : value (SlimLE Q) (x,y,z) ≤ (B:ℝ)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  unfold value
  have h : sInf {d | SlimLE Q d x y z} ≤ B/2 := Nat.sInf_le (half Q x y z a b c)
  exact_mod_cast (show sInf {d | SlimLE Q d x y z} * 2 ≤ B by omega)

omit [DecidableEq V] in
lemma mean_of_fraction [Nonempty V] (P : ℕ → V → V → V → Prop) (δ : ℕ)
    [∀ x y z, Decidable (P δ x y z)] (p : ℝ)
    (ex : ∀ x y z, ∃ d, P d x y z)
    (mo : ∀ x y z d, d ≤ δ → P d x y z → P δ x y z)
    (small : ((univ.filter fun t : V × V × V => P δ t.1 t.2.1 t.2.2).card : ℝ) /
      (Fintype.card V : ℝ)^3 ≤ p) :
    ((δ:ℝ)+1)*(1-p) ≤ mean P := by
  apply mean_lower (value P) (fun t => by unfold value; positivity) _ (by positivity)
    (univ.filter fun t : V × V × V => P δ t.1 t.2.1 t.2.2)
  · rintro ⟨x,y,z⟩ h
    let S := {d | P d x y z}
    have a : δ < sInf S := by
      by_contra! l
      exact h (mem_filter.mpr ⟨mem_univ _,mo x y z _ l (Nat.sInf_mem (show S.Nonempty from ex x y z))⟩)
    change (δ:ℝ) + 1 ≤ (sInf S : ℕ)
    exact_mod_cast (show δ+1 ≤ sInf S from a)
  · simpa [Fintype.card_prod,pow_succ,mul_assoc] using small

theorem lower [Nonempty V] (con : G.Connected) {g : ℕ → ℝ}
    (hg : ∀ w r, ((univ.filter fun v => G.dist w v = r).card : ℝ) ≤ g r) (hg0 : ∀ r, 0 ≤ g r)
    (δ D : ℕ) (ρ : ℝ) (hρ : ((univ.filter fun e : V × V => D < G.dist e.1 e.2).card : ℝ)
      = ρ * (Fintype.card V : ℝ) ^ 2) :
    ((δ:ℝ)+1) * (1-(3*ρ + (D+1)*nb g δ*√(T g D)/Fintype.card V)) ≤ mean (MinsizeLE Q) ∧
    ((δ:ℝ)+1) * (1-(3*ρ + (D+1)*nb g (δ+1)*√(T g D)/Fintype.card V)) ≤ mean (SlimLE Q) := by
  classical
  obtain ⟨a,b⟩ := thin_fraction Q con hg hg0 δ D ρ hρ
  refine ⟨mean_of_fraction _ δ _ ?_ ?_ a,mean_of_fraction _ δ _ ?_ ?_ b⟩
  · intro x y z
    exact ⟨G.dist y z + G.dist z x + G.dist x y,y,first Q y z,z,first Q z x,x,first Q x y,
      by omega,by omega,by omega⟩
  · rintro x y z d h ⟨a,u,b,v,c,w,i,j,k⟩
    exact ⟨a,u,b,v,c,w,i.trans h,j.trans h,k.trans h⟩
  · intro x y z
    exact ⟨_,half Q x y z (B:=G.dist x y + G.dist y z + G.dist z x) (by omega) (by omega) (by omega)⟩
  · rintro x y z d h ⟨i,j,k⟩
    refine ⟨?_,?_,?_⟩
    · intro v hv; obtain ⟨u,m,l⟩ := i v hv; exact ⟨u,m,l.trans h⟩
    · intro v hv; obtain ⟨u,m,l⟩ := j v hv; exact ⟨u,m,l.trans h⟩
    · intro v hv; obtain ⟨u,m,l⟩ := k v hv; exact ⟨u,m,l.trans h⟩

theorem upper [Nonempty V] (D B : ℕ) (db : D ≤ B) (diam : ∀ x y, G.dist x y ≤ B)
    (ρ : ℝ) (hρ : ((univ.filter fun e : V × V => D < G.dist e.1 e.2).card : ℝ)
      = ρ * (Fintype.card V : ℝ) ^ 2) :
    mean (SlimLE Q) ≤ (D:ℝ)/2 + 3*ρ*((B:ℝ)-D)/2 := by
  classical
  let far := univ.filter fun e : V × V => D < G.dist e.1 e.2
  let A := far ×ˢ (univ : Finset V)
  let f : (V × V) × V → V × V × V := fun p => (p.1.1,p.1.2,p.2)
  let g : (V × V) × V → V × V × V := fun p => (p.2,p.1.1,p.1.2)
  let h : (V × V) × V → V × V × V := fun p => (p.1.2,p.2,p.1.1)
  let bad := A.image f ∪ (A.image g ∪ A.image h)
  have n : (0:ℝ) < Fintype.card (V × V × V) := by exact_mod_cast Fintype.card_pos
  have prob : (bad.card:ℝ) / Fintype.card (V × V × V) ≤ 3*ρ := by
    have count : bad.card ≤ A.card + (A.card + A.card) :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
    rw [div_le_iff₀ n]
    calc
      _ ≤ ((A.card + (A.card + A.card) : ℕ) : ℝ) := by exact_mod_cast count
      _ = _ := by
        unfold A far
        rw [card_product,card_univ]
        simp only [Fintype.card_prod,Nat.cast_add,Nat.cast_mul,hρ]
        ring
  let X := fun t => (B:ℝ)/2 - value (SlimLE Q) t
  have pos : ∀ t, 0 ≤ X t := by
    rintro ⟨x,y,z⟩
    exact sub_nonneg.mpr (half_real Q x y z (diam _ _) (diam _ _) (diam _ _))
  have out : ∀ t, t ∉ bad → (B:ℝ)/2 - (D:ℝ)/2 ≤ X t := by
    rintro ⟨x,y,z⟩ ok
    apply sub_le_sub_left
    apply half_real
    · by_contra! l
      exact ok (mem_union_left _ (mem_image.mpr ⟨((x,y),z),by simp [A,far,l],rfl⟩))
    · by_contra! l
      exact ok (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨((y,z),x),by simp [A,far,l],rfl⟩)))
    · by_contra! l
      exact ok (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨((z,x),y),by simp [A,far,l],rfl⟩)))
  have m := mean_lower X pos _ (sub_nonneg.mpr (by gcongr)) bad out _ prob
  unfold X at m
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ n.ne'] at m
  unfold mean
  linarith

end Gilbert.TriangleMeans
#print axioms Gilbert.TriangleMeans.lower
#print axioms Gilbert.TriangleMeans.upper
