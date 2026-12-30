import TraceTail
namespace Gilbert.TraceGap
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.DisjointTraces Gilbert.TraceBudget Finset

def orient (x y : Slot) (h : x ≠ y) : Order3 :=
  ⟨x,y,other x y,h,by unfold other; simp only [ne_eq,Fin.ext_iff] at *; omega,
    by unfold other; simp only [ne_eq,Fin.ext_iff] at *; omega⟩

lemma hit {n : ℕ} (o : ℕ → Order3) (l : 0 < n)
    (a : (o 0).x ≠ (o 1).x) (b : (o n).x ≠ (o (n+1)).x) :
    2 ≤ events o (n+1) := by
  let f := fun i => min (moves (o i) (o (i+1))) 1
  have s : ({0,n} : Finset ℕ) ⊆ range (n+1) := by
    intro i hi; simp only [mem_insert,mem_singleton] at hi; rw [mem_range]; omega
  have z : 2 ≤ ∑ i ∈ ({0,n} : Finset ℕ), f i := by
    rw [sum_pair (Ne.symm l.ne')]
    simp only [f,moves,if_neg a,if_neg b]
    split_ifs <;> decide
  exact z.trans (sum_le_sum_of_subset_of_nonneg s (by intros; exact Nat.zero_le _))

theorem gap {t u : ℕ} {x y : ℕ → Slot} {p : ℕ → State} {op : ℕ → Action}
    {A B : Bool} {K : ℝ} (l : t < u)
    (a : x t ≠ x (t+1)) (b : x u ≠ x (u+1))
    (tr : ∀ i, t ≤ i → i ≤ u → Triangle (p i))
    (eq : ∀ i, t ≤ i → i ≤ u → Equations K (p i) (p (i+1)) (op i))
    (px : A = false → ∀ i, t ≤ i → i ≤ u+1 → 0 < (p i).r (x i))
    (py : B = false → ∀ i, t ≤ i → i ≤ u+1 → 0 < (p i).r (y i))
    (fx : ∀ i, t ≤ i → i ≤ u → Follows (p i) (p (i+1)) (op i) A (x i) (x (i+1)))
    (fy : ∀ i, t ≤ i → i ≤ u → Follows (p i) (p (i+1)) (op i) B (y i) (y (i+1))) :
    ∃ j, t ≤ j ∧ j ≤ u+1 ∧ x j = y j := by
  by_contra! h
  let j := fun i => min (t+i) (u+1)
  have lo (i) : t ≤ j i := by unfold j; omega
  have hi (i) : j i ≤ u+1 := min_le_right _ _
  let o := fun i => orient (x (j i)) (y (j i)) (h _ (lo i) (hi i))
  have z (i : ℕ) (m : i < u-t+1) : j i ≤ u := by unfold j; omega
  have s (i : ℕ) (m : i < u-t+1) : j (i+1) = j i+1 := by unfold j; omega
  have cap := corrected (p:=fun i => p (j i)) (op:=fun i => op (j i)) (n:=u-t+1) o A B
    (fun i m => tr _ (lo i) (z i m))
    (fun i m => by dsimp only; rw [s i m]; exact eq _ (lo i) (z i m))
    (fun e i => px e _ (lo i) (hi i)) (fun e i => py e _ (lo i) (hi i))
    (fun i m => by dsimp only [o,orient]; rw [s i m]; exact fx _ (lo i) (z i m))
    (fun i m => by dsimp only [o,orient]; rw [s i m]; exact fy _ (lo i) (z i m))
  have first : (o 0).x ≠ (o 1).x := by
    change x (j 0) ≠ x (j 1)
    rwa [show j 0 = t by unfold j; omega,show j 1 = t+1 by unfold j; omega]
  have last : (o (u-t)).x ≠ (o (u-t+1)).x := by
    change x (j (u-t)) ≠ x (j (u-t+1))
    rwa [show j (u-t) = u by unfold j; omega,show j (u-t+1) = u+1 by unfold j; omega]
  exact (show ¬ (2:ℕ) ≤ 1 by decide) ((hit o (by omega) first last).trans cap)


variable {phase : ℕ → Fin 3} {n : ℕ} {x y : ℕ → Slot}
  {K : ℝ} {p : ℕ → State} {op : ℕ → Action}

def switches (n : ℕ) (phase : ℕ → Fin 3) (x : ℕ → Slot) :=
  (range n).filter fun t => phase t = phase (t+1) ∧ x t ≠ x (t+1)

structure Track (n : ℕ) (phase : ℕ → Fin 3) (x : ℕ → Slot)
    (p : ℕ → State) (op : ℕ → Action) (A : Fin 3 → Bool) : Prop where
  follow : ∀ i < n, phase i = phase (i+1) →
    Follows (p i) (p (i+1)) (op i) (A (phase i)) (x i) (x (i+1))
  pos : ∀ i ≤ n, A (phase i) = false → 0 < (p i).r (x i)

def agrees (n : ℕ) (x y : ℕ → Slot) (t : ℕ) := t ≤ n ∧ x t = y t

variable {A B : Fin 3 → Bool}

lemma rules (mono : Monotone phase)
    (tr : ∀ i < n, Triangle (p i))
    (eq : ∀ i < n, Equations K (p i) (p (i+1)) (op i))
    (X : Track n phase x p op A) (Y : Track n phase y p op B)
    (co : ∀ i j k, i ≤ j → j ≤ k → k ≤ n → phase i = phase k →
      x i = y i → x k = y k → x j = y j) :
    Rules phase (agrees n x y) (switches n phase x) := by
  refine ⟨mono,fun _ m => (mem_filter.mp m).2.1,?_,?_⟩
  · intro i j k a b h c d
    exact ⟨b.trans d.1,co i j k a b d.1 h c.2 d.2⟩
  intro t mt u mu l h
  obtain ⟨_,_,z⟩ := mem_filter.mp mt
  obtain ⟨m,e,v⟩ := mem_filter.mp mu
  have un := mem_range.mp m
  have flat (i) (a : t ≤ i) (b : i ≤ u+1) : phase i = phase t :=
    le_antisymm ((mono b).trans_eq (h.trans e).symm) (mono a)
  have still (i) (a : t ≤ i) (b : i ≤ u) : phase i = phase (i+1) :=
    (flat i a (by omega)).trans (flat _ (by omega) (by omega)).symm
  obtain ⟨j,c,d,r⟩ := gap (A:=A (phase t)) (B:=B (phase t)) (op:=op) (p:=p) (K:=K)
    l z v (fun i _ b => tr i (by omega)) (fun i _ b => eq i (by omega))
    (fun g i a b => X.pos i (by omega) (by rw [flat i a b]; exact g))
    (fun g i a b => Y.pos i (by omega) (by rw [flat i a b]; exact g))
    (fun i a b => by rw [← flat i a (by omega)]; exact X.follow i (by omega) (still i a b))
    (fun i a b => by rw [← flat i a (by omega)]; exact Y.follow i (by omega) (still i a b))
  exact ⟨j,c,d,by omega,r⟩

theorem pair (mono : Monotone phase)
    (tr : ∀ i < n, Triangle (p i))
    (eq : ∀ i < n, Equations K (p i) (p (i+1)) (op i))
    (X : Track n phase x p op A) (Y : Track n phase y p op B)
    (co : ∀ i j k, i ≤ j → j ≤ k → k ≤ n → phase i = phase k →
      x i = y i → x k = y k → x j = y j)
    (long : 15 < (switches n phase x).card) :
    ∃ u, TraceTail.dense phase (agrees n x y) (switches n phase x) u ∧
      ((switches n phase x).filter fun i => u < i).card ≤ 12 ∧
      ((switches n phase y).filter fun i => u < i).card ≤ 12 := by
  have a := rules mono tr eq X Y co
  have b := rules mono tr eq Y X
    (fun i j k l h m g s t => (co i j k l h m g s.symm t.symm).symm)
  have same : agrees n y x = agrees n x y := by
    funext t; simp [agrees,eq_comm]
  rw [same] at b
  apply TraceTail.last_pair a b _ long
  intro i g
  simp only [switches,mem_filter,g.1.2,g.2.2]

end Gilbert.TraceGap
#print axioms Gilbert.TraceGap.gap
#print axioms Gilbert.TraceGap.pair
