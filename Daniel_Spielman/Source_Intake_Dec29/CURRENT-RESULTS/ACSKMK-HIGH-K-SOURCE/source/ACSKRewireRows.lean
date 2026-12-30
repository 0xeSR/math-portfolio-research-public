import ACSKRewire
namespace ACSKGraph
open ACSK Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

lemma orig_sym {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (x y : V N P) :
    (initialGraph N q k P hN M).weight x y=(initialGraph N q k P hN M).weight y x := by
  simp [initialGraph,pairWeight,Sym2.eq_swap]
lemma orig_nonneg {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0<M) (hk:0<k) (x y : V N P) :
    0≤(initialGraph N q k P hN M).weight x y := by
  simp only [initialGraph,pairWeight]
  apply Finset.sum_nonneg
  intro e _;split_ifs;exact (weight_pos _ _ _ _ _ hM hk e).le;exact le_rfl

lemma orig_diag {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (x : V N P) :
    (initialGraph N q k P hN M).weight x x=0 := by
  simp only [initialGraph]
  apply pairWeight_nonedge
  intro e he;have hh := no_loop N q k P hN e
  rw [he,Sym2.mk_isDiag_iff] at hh;exact hh rfl

lemma orig_HH {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (x y : Fin N) (h:x≠y) :
    (initialGraph N q k P hN M).weight (.h x) (.h y)=M :=
  pairWeight_edge N q k P hN M (.inl ⟨s(x,y),by simpa using h⟩) _ _ rfl

lemma orig_JJ {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (x y : Fin N) (h:x≠y) :
    (initialGraph N q k P hN M).weight (.j x) (.j y)=M :=
  pairWeight_edge N q k P hN M (.inr (.inl ⟨s(x,y),by simpa using h⟩)) _ _ rfl

lemma orig_HJ {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (x y : Fin N) :
    (initialGraph N q k P hN M).weight (.h x) (.j y)=0 := by
  simp only [initialGraph]
  apply pairWeight_nonedge
  intro e he
  have ht := congrArg (Sym2.map tag) he
  rcases e with a | a | a | a | a | a | a | a
  all_goals simp only [endpoint] at ht
  all_goals simp only [tag_h_clique,tag_j_clique,Sym2.map_mk] at ht
  all_goals simp only [tag,Sym2.eq_iff] at ht
  all_goals norm_num at ht

lemma orig_bridge_row {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (y : V N P) :
    (initialGraph N q k P hN M).weight (bridgeV hN) y=
       match y with
       | .j i => if i.val=0 then 0 else M
       | .v => weak k
       | _ => 0 := by
  cases y with
  | j i =>
    by_cases hi:i.val=0
    · have he:i=⟨0,by omega⟩ := Fin.ext hi
      rw [he];simp [bridgeV,orig_diag]
    · simp [hi];apply orig_JJ;exact fun he => hi (congrArg Fin.val he.symm)
  | h i => rw [orig_sym];exact orig_HJ _ _ _ _
  | v =>
    have he := pairWeight_edge N q k P hN M
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) (bridgeV hN) .v (by simp [bridgeV,endpoint,Sym2.eq_swap])
    simpa [weight,weak,div_div] using he
  | u | pad =>
    simp only [initialGraph]
    apply pairWeight_nonedge
    intro e he
    have ht := congrArg (Sym2.map tag) he
    rcases e with a | a | a | a | a | a | a | a
    all_goals simp only [endpoint,bridgeV] at ht
    all_goals simp only [tag_h_clique,tag_j_clique,Sym2.map_mk] at ht
    all_goals simp only [tag,Sym2.eq_iff] at ht
    all_goals norm_num at ht

theorem rew_bridge_row {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (D : ℕ) (y : V N P) :
    (rewGraph D (initialGraph N q k P hN M)).weight (bridgeV hN) y=
       match y with
       | .j i => if 0 < i.val ∧ i.val≤D then M else 0
       | .v => weak k
       | _ => 0 := by
  cases y with
  | u => exact orig_bridge_row hN M (V.u : V N P)
  | v => exact orig_bridge_row hN M (V.v : V N P)
  | pad i => exact orig_bridge_row hN M (V.pad i : V N P)
  | h i =>
    simpa [rewGraph,rewirePair,bridgeV] using orig_bridge_row (P:=P) hN M (.h i)
  | j i =>
    by_cases hp:D < i.val
    · simp [rewGraph,rewirePair,bridgeV,hp,orig_HJ,show ¬i.val≤D by omega]
    · have h := orig_bridge_row (P:=P) hN M (.j i)
      by_cases hi:i.val=0 <;>
        simpa [rewGraph,rewirePair,bridgeV,hp,hi,show i.val≤D by omega,
          show 0 < i.val ↔ i.val≠0 by omega] using h

lemma rew_input_j_energy {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM : 0≤M) (D : ℕ) :
    (∑ y : V N P,(rewGraph D (initialGraph N q k P hN M)).weight (bridgeV hN) y) ≤ weak k+(N:ℝ)*M := by
  let U (y : V N P) : ℝ := if y=.v then weak k else match y with | .j _ => M | _ => 0
  have hh (y : V N P) : (rewGraph D (initialGraph N q k P hN M)).weight (bridgeV hN) y≤U y := by
    rw [rew_bridge_row];cases y <;> simp [U] <;> split_ifs <;> linarith
  apply (Finset.sum_le_sum (s:=univ) (fun y _=>hh y)).trans_eq
  rw [← (vertexEquiv N P).symm.sum_comp]
  simp [U,vertexEquiv,Fintype.sum_sum_type]

#print axioms rew_bridge_row
#print axioms rew_input_j_energy
end
end ACSKGraph
