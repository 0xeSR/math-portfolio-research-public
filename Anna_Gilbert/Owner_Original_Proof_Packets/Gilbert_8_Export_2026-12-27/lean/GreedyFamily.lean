import Applications
/-! Q5, Proposition C‴. Enumerate the broken-cycle incidence family.
A path chooses one bit per diamond, a stage-two branch and a pendant copy.
Labels with identical incidence (e.g. along an entrance path) are identified. -/
namespace Gilbert.GreedyFamily
open Finset
open scoped Classical

abbrev Path := Σ i : ℕ, Fin i → Bool
abbrev Cycle := Path × Bool × Bool
inductive Label where
  | gate (i : ℕ)
  | branch (i : ℕ) (p : Fin i) (b : Bool)
  | stage (b : Bool)
  | copy (b : Bool)
open Label

def hit : Label → Cycle → Prop
  | gate i, c => c.1.1 = i
  | branch i p b, c => ∃ e : c.1.1 = i, c.1.2 (Fin.cast e.symm p) = b
  | stage b, c => c.2.1 = b
  | copy b, c => c.2.2 = b

noncomputable def paths (i : ℕ) : Finset Path :=
  univ.image (fun f : Fin i → Bool => (⟨i,f⟩ : Path))
noncomputable def live (k : ℕ) : Finset Cycle :=
  ((range k).biUnion paths) ×ˢ univ ×ˢ univ
noncomputable def block (i : ℕ) : Finset Cycle := paths i ×ˢ univ ×ˢ univ
noncomputable def load (F : Finset Cycle) (e : Label) := (F.filter (hit e)).card

lemma path_iff (i : ℕ) (p : Path) : p ∈ paths i ↔ p.1 = i := by
  rcases p with ⟨j,g⟩
  simp only [paths,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨f,e⟩; exact (congrArg Sigma.fst e).symm
  · intro e; subst j; exact ⟨g,rfl⟩

lemma live_iff (k : ℕ) (c : Cycle) : c ∈ live k ↔ c.1.1 < k := by
  simp [live,path_iff]

lemma paths_card (i : ℕ) : (paths i).card = 2^i := by
  unfold paths
  rw [card_image_of_injective _ (by intro a b h; simpa using h)]
  simp

lemma block_iff (i : ℕ) (c : Cycle) : c ∈ block i ↔ c.1.1 = i := by
  simp [block,path_iff]

lemma gate_load (k i : ℕ) (h : i < k) : load (live k) (gate i) = 4 * 2^i := by
  have e : (live k).filter (hit (gate i)) = block i := by
    ext c
    rw [mem_filter,live_iff,block_iff]
    simp only [hit]
    exact ⟨And.right,fun a => ⟨a ▸ h,a⟩⟩
  rw [load,e,block,card_product,paths_card]
  simp; ring

lemma paths_total (k : ℕ) : ((range k).biUnion paths).card + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have d : Disjoint (paths k) ((range k).biUnion paths) := by
      rw [disjoint_left]
      intro p a b
      obtain ⟨i,h,u⟩ := mem_biUnion.mp b
      have := mem_range.mp h
      have := (path_iff k p).mp a
      have := (path_iff i p).mp u
      omega
    rw [range_add_one,biUnion_insert,card_union_of_disjoint d,paths_card,pow_succ]
    omega

lemma two_branches (b : Bool) (k : ℕ) :
    load (live k) (stage b) + 2 = 2 * 2^k ∧ load (live k) (copy b) + 2 = 2 * 2^k := by
  let P := (range k).biUnion paths
  have a : (live k).filter (hit (stage b)) = P ×ˢ ({b} : Finset Bool) ×ˢ univ := by
    ext c; simp only [live,P,hit,mem_product,mem_univ,and_true,mem_filter,mem_singleton]
  have d : (live k).filter (hit (copy b)) = P ×ˢ univ ×ˢ ({b} : Finset Bool) := by
    ext c; simp only [live,P,hit,mem_product,mem_univ,true_and,and_true,mem_filter,mem_singleton]
  simp only [load,a,d,card_product,card_univ,card_singleton,Fintype.card_bool]
  have e : P.card + 1 = 2^k := paths_total k
  omega

lemma branch_lt {i k : ℕ} (p : Fin i) (b : Bool) (h : i < k) :
    load (live k) (branch i p b) < load (live k) (gate i) := by
  apply card_lt_card
  constructor
  · intro c hc
    obtain ⟨a,e,_⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨a,e⟩
  · intro sub
    let c : Cycle := (⟨i,fun _ => !b⟩,false,false)
    have m : c ∈ (live k).filter (hit (gate i)) := mem_filter.mpr ⟨(live_iff k c).mpr h,rfl⟩
    obtain ⟨_,x⟩ := (mem_filter.mp (sub m)).2
    cases b <;> contradiction

lemma best (k : ℕ) (e : Label) (ne : e ≠ gate k) :
    load (live (k+1)) e < load (live (k+1)) (gate k) := by
  rw [gate_load _ _ (by omega)]
  have pos : 0 < (2:ℕ)^k := by positivity
  have old (i : ℕ) (l : i < k) : load (live (k+1)) (gate i) < 4 * 2^k := by
    rw [gate_load _ _ (by omega)]
    have := pow_lt_pow_right₀ (show (1:ℕ) < 2 by decide) l
    omega
  have zero (e : Label) (h : ∀ c, hit e c → k < c.1.1) : load (live (k+1)) e = 0 := by
    rw [load,card_eq_zero,filter_eq_empty_iff]
    intro c m a
    have := (live_iff _ c).mp m
    have := h c a
    omega
  cases e with
  | gate i =>
    by_cases l : i < k
    · exact old i l
    have d : i ≠ k := fun e => ne (by rw [e])
    rw [zero _ (fun c h => by simp only [hit] at h; omega)]; omega
  | branch i p b =>
    by_cases l : i < k+1
    · have h := branch_lt p b l
      rw [gate_load _ _ l] at h
      exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    · rw [zero _ (by rintro c ⟨a,_⟩; omega)]; omega
  | stage b =>
    have h := (two_branches b (k+1)).1
    rw [pow_succ] at h; omega
  | copy b =>
    have h := (two_branches b (k+1)).2
    rw [pow_succ] at h; omega

def Run : ℕ → Finset Cycle → Prop
  | 0,F => F = ∅
  | n+1,F => F.Nonempty ∧ ∃ e, (∀ d, load F d ≤ load F e) ∧
      Run n (F.filter (fun c => ¬ hit e c))

lemma remainder (k : ℕ) :
    (live (k+1)).filter (fun c => ¬ hit (gate k) c) = live k := by
  ext c
  simp only [mem_filter,live_iff,hit]
  omega

lemma nonempty (k : ℕ) : (live (k+1)).Nonempty :=
  ⟨(⟨k, fun _ => false⟩,false,false),(live_iff _ _).mpr (Nat.lt_succ_self k)⟩

theorem greedy (k n : ℕ) : Run n (live k) ↔ n = k := by
  induction k generalizing n with
  | zero =>
    have z : live 0 = ∅ := by simp [live]
    cases n <;> simp [Run,z]
  | succ k ih =>
    cases n with
    | zero => simp [Run,(nonempty k).ne_empty]
    | succ n =>
      rw [Run,Nat.succ.injEq]
      constructor
      · rintro ⟨_,e,m,r⟩
        have eq : e = gate k := by
          by_contra h
          exact (best k e h).not_ge (m _)
        rw [eq,remainder] at r
        exact (ih n).mp r
      · intro h
        refine ⟨nonempty k,gate k,?_,by rw [remainder]; exact (ih n).mpr h⟩
        intro d
        by_cases a : d = gate k
        · rw [a]
        · exact (best k d a).le

def Covers (k : ℕ) (S : Finset Label) := ∀ c ∈ live k, ∃ e ∈ S, hit e c

theorem optimum (k : ℕ) (hk : 2 ≤ k) :
    (∃ S, S.card = 2 ∧ Covers k S) ∧ ∀ S, Covers k S → 2 ≤ S.card := by
  constructor
  · refine ⟨{stage true,stage false},by simp,?_⟩
    intro c _
    cases h : c.2.1
    · exact ⟨stage false,by simp,h⟩
    · exact ⟨stage true,by simp,h⟩
  · intro S cov
    let x : Cycle := (⟨0,fun _ => false⟩,false,false)
    let y : Cycle := (⟨1,fun _ => true⟩,true,true)
    obtain ⟨e,he,a⟩ := cov x ((live_iff _ x).mpr (show 0 < k by omega))
    obtain ⟨f,hf,b⟩ := cov y ((live_iff _ y).mpr (show 1 < k by omega))
    have ne : e ≠ f := by
      rintro rfl
      cases e <;> simp [hit,x,y] at a b <;> simp_all; omega
    have t := card_le_card (show ({e,f} : Finset Label) ⊆ S from
      insert_subset he (singleton_subset_iff.mpr hf))
    simpa [ne] using t

noncomputable def vertices (k : ℕ) : ℝ := (5*(k:ℝ)^2 - 5*k + 18)/2

theorem unbounded (C : ℝ) (hc : 0 ≤ C) (K : ℕ) :
    ∃ k ≥ K, 2 ≤ k ∧ Run k (live k) ∧
      (∀ S, Covers k S → 2 ≤ S.card) ∧ (∃ S, S.card = 2 ∧ Covers k S) ∧
      (k:ℝ)/2 > C * 4 * Real.log (vertices k) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max (32*C) ((K:ℝ)+2))
  have lt := (max_lt_iff.mp ht).1
  have kt := (max_lt_iff.mp ht).2
  have kt' : K+2 < t := by exact_mod_cast kt
  have h : 2 ≤ t^2 := by nlinarith
  have l : K ≤ t^2 := by nlinarith
  refine ⟨t^2,l,h,(greedy _ _).mpr rfl,(optimum _ h).2,(optimum _ h).1,?_⟩
  have v : 2 ≤ ((t^2:ℕ):ℝ) := by exact_mod_cast h
  have p : 0 < (t:ℝ) := by linarith
  have low : 0 < vertices (t^2) := by unfold vertices; nlinarith
  have high : vertices (t^2) ≤ (3 * ((t^2:ℕ):ℝ))^2 := by unfold vertices; nlinarith
  have log := Real.log_le_log low high
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Nat.cast_pow,Real.log_pow] at log
  push_cast at log ⊢
  have u : Real.log (vertices (t^2)) ≤ 4*(t:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos p, Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  nlinarith [mul_lt_mul_of_pos_right lt p,mul_le_mul_of_nonneg_left u hc]

end Gilbert.GreedyFamily
#print axioms Gilbert.GreedyFamily.greedy
#print axioms Gilbert.GreedyFamily.optimum
#print axioms Gilbert.GreedyFamily.unbounded
