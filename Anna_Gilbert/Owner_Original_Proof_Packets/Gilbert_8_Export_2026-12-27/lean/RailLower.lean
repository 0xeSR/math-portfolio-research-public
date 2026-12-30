import RailGraph
/-! No assumptions about the structure of other broken cycles are needed.
The local quadrilaterals exhaust the entire budget. -/
namespace Gilbert.RailLower
open Finset
open Gilbert.Glue (PM)
open Gilbert.RailGraph Gilbert.RailGraph.V
variable {n T : ℕ} {x : ℕ → ℕ} {io : Bool}
open scoped Classical

def square (i : Idx n) : Finset (Sym2 (V n)) :=
  {s(pre i true,pre i false), s(post i true,post i false),
   s(pre i true,post i true), s(pre i false,post i false)}

lemma exclusive {i j : Idx n} {e : Sym2 (V n)}
    (a : e ∈ square i) (b : e ∈ square j) : i = j := by
  simp only [square,mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl|rfl|rfl <;> simp [] at b <;> exact b

lemma forced (d : V n → V n → ℝ) (p : PM univ d) (S : Finset (Sym2 (V n)))
    (sz : S.card ≤ n+1)
    (ok : ∀ a b, Arc a b → s(a,b) ∉ S → d a b = val T x a b) :
    ∃ c : Idx n → Sym2 (V n), (∀ i, c i ∈ square i) ∧ S = univ.image c := by
  have hit : ∀ i : Idx n, ∃ e, e ∈ square i ∧ e ∈ S := by
    intro i
    by_contra! miss
    have a := ok _ _ (.first i) (miss _ (by simp [square]))
    have b := ok _ _ (.second i) (miss _ (by simp [square]))
    have c := ok _ _ (.short i true) (miss _ (by simp [square]))
    have e := ok _ _ (.short i false) (miss _ (by simp [square]))
    simp only [Gilbert.RailGraph.val,if_true] at a b c e
    have tri := fun u v w => p.tri u (mem_univ _) v (mem_univ _) w (mem_univ _)
    linarith only [a,b,c,e,p.symm (post i false) (mem_univ _) (pre i false) (mem_univ _),
      tri (pre i true) (post i true) (pre i false),tri (post i true) (post i false) (pre i false)]
  choose c h m using hit
  have inj : Function.Injective c := fun i j e => exclusive (h i) (e.symm ▸ h j)
  refine ⟨c,h,Eq.symm (eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => m i)) ?_)⟩
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  exact sz

noncomputable def color (c : Idx n → Sym2 (V n)) (i : ℕ) : Bool :=
  if h : i < n+1 then decide (c ⟨i,h⟩ = s(pre ⟨i,h⟩ true,post ⟨i,h⟩ true)) else false

lemma clean (c : Idx n → Sym2 (V n)) (a : ∀ i, c i ∈ square i)
    (u v : V n) (h : ∀ i, s(u,v) ∉ square i) : s(u,v) ∉ univ.image c := by
  intro e
  obtain ⟨i,_,z⟩ := mem_image.mp e
  exact h i (z ▸ a i)

lemma other (c : Idx n → Sym2 (V n)) (a : ∀ i, c i ∈ square i)
    (i : Idx n) (b : Bool) (h : color c i ≠ b) :
    s(pre i b,post i b) ∉ univ.image c := by
  intro e
  obtain ⟨j,_,z⟩ := mem_image.mp e
  have m : s(pre i b,post i b) ∈ square i := by cases b <;> simp [square]
  have r : j = i := exclusive (a j) (z.symm ▸ m)
  subst j
  apply h
  cases b <;> simp [color,i.isLt,z]

lemma sum_rail {f : ℕ → Bool} (d : V n → V n → ℝ) (p : PM univ d) (b : Bool)
    (start : d s (pre 0 b) = (T:ℝ)+3)
    (step : ∀ i : Idx n, d (pre i b) (post i b) ≤ 2+2*((if f i = b then x i else 0 : ℕ):ℝ))
    (gap : ∀ i j : Idx n, j.val = i.val+1 → d (post i b) (pre j b) = 4)
    (finish : d (post (Fin.last n) b) t = (T:ℝ)+3)
    (long : d s t = W T n) : T ≤ part x f b (n+1) := by
  have tri := fun u v w => p.tri u (mem_univ _) v (mem_univ _) w (mem_univ _)
  have aux : ∀ (i : ℕ) (h : i < n+1),
      d s (post ⟨i,h⟩ b) ≤ (T:ℝ)+3+6*i+2+2*part x f b (i+1) := by
    intro i
    induction i with
    | zero =>
      intro h
      have k := step 0
      have z := tri s (pre 0 b) (post 0 b)
      simp only [part,sum_range_succ,range_zero,sum_empty,zero_add,Nat.cast_zero,
        show (⟨0,h⟩ : Idx n) = 0 from rfl]
      simp only [Fin.val_zero] at k
      linarith
    | succ i ih =>
      intro h
      let u : Idx n := ⟨i,by omega⟩
      let v : Idx n := ⟨i+1,h⟩
      have g := gap u v rfl
      have k := step v
      have a := ih u.isLt
      have l := tri s (post u b) (pre v b)
      have r := tri s (pre v b) (post v b)
      have add : part x f b (i+1+1) = part x f b (i+1) + (if f v = b then x v else 0) :=
        sum_range_succ _ _
      rw [add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      change d s (post v b) ≤ _
      change d s (post u b) ≤ _ at a
      linarith only [g,k,a,l,r]
  have a := aux n (by omega)
  change d s (post (Fin.last n) b) ≤ _ at a
  unfold W at long
  have h : (T:ℝ) ≤ part x f b (n+1) := by
    linarith only [a,long,finish,tri s (post (Fin.last n) b) t]
  exact_mod_cast h

theorem necessity (totalWeight : ∑ i ∈ range (n+1), x i = 2*T) (fit : Fits n T x io) :
    Split n T x := by
  obtain ⟨d,S,p,sz,ok⟩ := fit
  have k := fun a b (e : Arc (n:=n) a b) => (ok a b e).1
  obtain ⟨c,h,rfl⟩ := forced d p S sz k
  have cleanEdge := fun a b e h' => k a b e (clean c h a b h')
  have half : ∀ b, T ≤ part x (color c) b (n+1) := by
    intro b
    apply sum_rail d p b
    · exact cleanEdge _ _ (.entry b) (by intro i; simp [square])
    · intro i
      split
      · have l := cleanEdge _ _ (.left i b) (by intro j; simp [square])
        have r := cleanEdge _ _ (.right i b) (by intro j; simp [square])
        simp only [Gilbert.RailGraph.val] at l r
        linarith only [l,r,p.tri (pre i b) (mem_univ _) (mid i b) (mem_univ _) (post i b) (mem_univ _)]
      · rename_i miss
        have u := k _ _ (.short i b) (other c h i b miss)
        simp [Gilbert.RailGraph.val] at u
        simp [u]
    · intro i j m
      have ne : j ≠ i := by intro e; subst j; omega
      have a := cleanEdge _ _ (.gap i j b m) (by intro z; simp [square]; grind)
      simpa [Gilbert.RailGraph.val,ne] using a
    · exact cleanEdge _ _ (.exit b) (by intro i; simp [square])
    · exact cleanEdge _ _ .long (by intro i; simp [square])
  have a := total x (color c) (n+1)
  have l := half true
  have r := half false
  refine ⟨color c,fun b => ?_⟩
  cases b <;> omega

end Gilbert.RailLower
#print axioms Gilbert.RailLower.necessity
