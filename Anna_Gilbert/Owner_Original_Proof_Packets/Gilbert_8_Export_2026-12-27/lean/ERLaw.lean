import GiantLimit
/-! Finite law of the largest component of G(n,λ/n). One independent
Bernoulli bit per unordered pair. Ties between largest components are
resolved by a fixed choice. The empty index has a dummy singleton. -/
namespace Gilbert.ERLaw
open Gilbert.GiantLimit SimpleGraph Finset
open scoped Classical

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev SampleSpace (n : ℕ) := Pair n → Bool

variable {n : ℕ}
def graph (b : SampleSpace n) : SimpleGraph (Fin n) where
  Adj i j := (∃ h : i < j, b ⟨(i,j),h⟩ = true) ∨ (∃ h : j < i, b ⟨(j,i),h⟩ = true)
  symm := fun _ _ h => h.symm
  loopless := by intro i h; simp at h

lemma adj_bit (b : SampleSpace n) {i j : Fin n} (h : i < j) :
    (graph b).Adj i j ↔ b ⟨(i,j),h⟩ = true := by
  constructor
  · rintro (⟨_,e⟩|⟨l,_⟩)
    · exact e
    · exact (h.not_ge l.le).elim
  · exact fun e => .inl ⟨h,e⟩

noncomputable def prob (lam : ℝ) (n : ℕ) := min 1 (max 0 (lam / n))
noncomputable def factor (p : ℝ) (b : Bool) := if b then p else 1-p
noncomputable def weight (lam : ℝ) (b : SampleSpace n) :=
  ∏ i : Pair n, factor (prob lam n) (b i)

lemma nn (lam : ℝ) (b : SampleSpace n) : 0 ≤ weight lam b := by
  have a : 0 ≤ prob lam n := le_min zero_le_one (le_max_left _ _)
  have c : prob lam n ≤ 1 := min_le_left _ _
  apply prod_nonneg
  intro i _
  unfold factor; split <;> linarith

lemma norm (lam : ℝ) (n : ℕ) : ∑ b : SampleSpace n, weight lam b = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Pair n) (b : Bool) => factor (prob lam n) b)]
  simp [factor]

lemma exact_parameter {lam : ℝ} (a : 0 < lam) (h : lam ≤ n) : prob lam n = lam/n := by
  have k := a.trans_le h
  rw [prob,max_eq_right (by positivity),min_eq_right ((div_le_one k).mpr h)]

lemma largest (G : SimpleGraph (Fin n)) (h : 0 < n) :
    ∃ C : G.ConnectedComponent, ∀ B : G.ConnectedComponent, Nat.card B ≤ Nat.card C := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have non : (univ : Finset G.ConnectedComponent).Nonempty :=
    ⟨G.connectedComponentMk ⟨0,h⟩,mem_univ _⟩
  obtain ⟨C,_,l⟩ := exists_max_image univ (fun B : G.ConnectedComponent => Nat.card B) non
  exact ⟨C,fun B => l B (mem_univ _)⟩

noncomputable def relabel {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) : Sample := by
  letI : Fintype C := Fintype.ofFinite _
  let e := Fintype.equivFin C
  let H := C.toSimpleGraph.comap e.symm
  let f : C.toSimpleGraph →g H :=
    { toFun := e
      map_rel' := by
        intro x y a
        change C.toSimpleGraph.Adj (e.symm (e x)) (e.symm (e y))
        simpa using a }
  exact ⟨_,H,Connected.map f e.surjective C.connected_toSimpleGraph⟩

noncomputable def giant (b : SampleSpace n) : Sample :=
  if h : 0 < n then relabel (largest (graph b) h).choose
  else ⟨1,⊤,connected_top⟩

lemma giant_max (b : SampleSpace n) (h : 0 < n) :
    ∃ C : (graph b).ConnectedComponent, giant b = relabel C ∧
      (giant b).N = Nat.card C ∧ ∀ B : (graph b).ConnectedComponent, Nat.card B ≤ Nat.card C := by
  rw [giant,dif_pos h]
  refine ⟨_,rfl,?_,(largest (graph b) h).choose_spec⟩
  letI : Fintype (largest (graph b) h).choose := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  rfl

noncomputable def law (lam : ℝ) : Law where
  support n := (univ : Finset (SampleSpace n)).image giant
  mass n s := ∑ b : SampleSpace n, if giant b = s then weight lam b else 0
  nn n s := sum_nonneg (fun b _ => by split; exact nn lam b; exact le_rfl)
  norm n := by
    rw [sum_comm]
    apply Eq.trans _ (norm lam n)
    apply sum_congr rfl
    intro b _
    simp [mem_image_of_mem giant (mem_univ b)]

theorem probability (lam : ℝ) (n : ℕ) (event : Sample → Prop) :
    (∑ s ∈ ((law lam).support n).filter event, (law lam).mass n s) =
      ∑ b : SampleSpace n, if event (giant b) then weight lam b else 0 := by
  unfold law
  simp only
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp [mem_image_of_mem giant (mem_univ b)]

end Gilbert.ERLaw
#print axioms Gilbert.ERLaw.probability
#print axioms Gilbert.ERLaw.giant_max
