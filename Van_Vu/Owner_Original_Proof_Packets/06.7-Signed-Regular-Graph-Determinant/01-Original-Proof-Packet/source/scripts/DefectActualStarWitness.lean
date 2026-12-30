import scripts.DefectActualStarDegreeBalance
/-! The witness flux in the same-size star surgery has the exact occupancy
law on each fixed underlying graph. Target-root and remote-tail choices
are genuinely uniform iid before validity; a geometry certificate must
lose an old edge and hence its vertex set must contain one of these marks. -/
noncomputable section
open scoped BigOperators Classical symmDiff
open Vu.DefectActualStarSurgery Vu.DefectActualStarDegreeBalance
  Vu.DefectUniformGraphEndpoint Vu.DefectActualRegularSwitchLaw
namespace Vu.DefectActualStarWitness
variable {N d j : ℕ}
def avoids (g : RegularGraph N d) (S : Finset (Fin N)) (t : Coordinates g j) : Prop :=
  (∀ i,t.1 i∉S) ∧ ∀ i k,(t.2.2 i k).1∉S
abbrev Outside (S : Finset (Fin N)) :={v : Fin N // v∉S}
abbrev Remote (g : RegularGraph N d) (S : Finset (Fin N)) :={e : OrientedEdge g // e.1∉S}
abbrev AvoidCoordinates (g : RegularGraph N d) (S : Finset (Fin N)) (j : ℕ):=
  Σ r : Fin j→Outside S, ((i:Fin j)→(Fin d ≃ g.val.neighborSet (r i).val)) ×
    (Fin j→Fin d→Remote g S)

def remoteEquiv (g : RegularGraph N d) (S : Finset (Fin N)) :
    Remote g S ≃ (Σ v : Outside S,g.val.neighborSet v.val) where
  toFun s:=⟨⟨s.val.1,s.property⟩,s.val.2⟩
  invFun s:=⟨⟨s.1.val,s.2⟩,s.1.property⟩
  left_inv s:=by rcases s with ⟨⟨a,b⟩,h⟩;rfl
  right_inv s:=by rcases s with ⟨⟨a,h⟩,b⟩;rfl

theorem outside_card (S : Finset (Fin N)) : Fintype.card (Outside S)=N-S.card := by
  rw [Fintype.card_subtype_compl (fun v:Fin N=>v∈S),Fintype.card_fin,Fintype.card_coe]

theorem remote_card (g : RegularGraph N d) (S : Finset (Fin N)) :
    Fintype.card (Remote g S)=(N-S.card)*d := by
  rw [Fintype.card_congr (remoteEquiv g S),Fintype.card_sigma]
  simp only [SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq,Finset.sum_const,Finset.card_univ,
    outside_card,nsmul_eq_mul]
  norm_cast

def avoidEquiv (g : RegularGraph N d) (S : Finset (Fin N)) (j : ℕ) :
    {t : Coordinates g j // avoids g S t} ≃ AvoidCoordinates g S j where
  toFun s:=⟨fun i=>⟨s.val.1 i,s.property.1 i⟩,s.val.2.1,
    fun i k=>⟨s.val.2.2 i k,s.property.2 i k⟩⟩
  invFun t:=⟨⟨fun i=>(t.1 i).val,t.2.1,fun i k=>(t.2.2 i k).val⟩,
    ⟨fun i=>(t.1 i).property,fun i k=>(t.2.2 i k).property⟩⟩
  left_inv s:=by rcases s with ⟨⟨r,L,E⟩,hr,hE⟩;rfl
  right_inv t:=by rcases t with ⟨r,L,E⟩;rfl

theorem avoids_card (g : RegularGraph N d) (S : Finset (Fin N)) (j : ℕ) :
    Fintype.card {t : Coordinates g j // avoids g S t}=
      (N-S.card)^j*(d.factorial^j*((N-S.card)*d)^(d*j)) := by
  rw [Fintype.card_congr (avoidEquiv g S j)]
  have E (v : Fin N) : Fin d ≃ g.val.neighborSet v :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,SimpleGraph.card_neighborSet_eq_degree,g.property.degree_eq])
  have hc (v : Fin N) : Fintype.card (Fin d ≃ g.val.neighborSet v)=d.factorial := by
    rw [Fintype.card_equiv (E v),Fintype.card_fin]
  unfold AvoidCoordinates
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _r : Fin j→Outside S,d.factorial^j*((N-S.card)*d)^(d*j) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Fintype.card_prod,Fintype.card_pi]
      simp_rw [hc]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,remote_card,←pow_mul]
    _ = _ := by simp [outside_card]

theorem factor_count (a d j : ℕ) :
    a^j*(d.factorial^j*(a*d)^(d*j))=a^(j+d*j)*(d.factorial^j*d^(d*j)) := by
  rw [mul_pow,pow_add];ring

/-- Literal finite probability of avoiding the witness vertices at every
root and every oriented remote tail. -/
theorem exact_avoid_probability (g : RegularGraph N d) (S : Finset (Fin N)) (j : ℕ) (hN : 0<N) (hd : 0<d) :
    (Fintype.card {t : Coordinates g j // avoids g S t}:ℝ)/(Fintype.card (Coordinates g j):ℝ) =
      (1-(S.card:ℝ)/(N:ℝ))^(j+d*j) := by
  rw [avoids_card,coordinates_cardinality,factor_count,factor_count]
  have hS : S.card≤N := by simpa using S.card_le_univ
  have hc : (d.factorial^j*d^(d*j):ℝ)≠0 := by positivity
  push_cast [hS]
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [mul_div_mul_right _ _ hc,←div_pow]
  congr 1
  field_simp

theorem witness_hit_probability (g : RegularGraph N d) (S : Finset (Fin N)) (j : ℕ)
    (hN : 0<N) (hd : 0<d) :
    1-(Fintype.card {t : Coordinates g j // avoids g S t}:ℝ)/(Fintype.card (Coordinates g j):ℝ)
       ≤ ((j+d*j:ℕ):ℝ)*(S.card:ℝ)/(N:ℝ) := by
  rw [exact_avoid_probability g S j hN hd]
  have hs : S.card≤N:=by simpa using S.card_le_univ
  have hs' : (S.card:ℝ)/(N:ℝ)≤1 := (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hs)
  have hh:=one_add_mul_le_pow (show -2≤ -((S.card:ℝ)/(N:ℝ)) by linarith) (j+d*j)
  rw [←sub_eq_add_neg] at hh
  rw [mul_div_assoc]
  rw [mul_neg] at hh
  linarith only [hh]

theorem old_witness_hit (G : SimpleGraph (Fin N)) (m : Marks N d j)
    (old : fam m≤G) (fresh : ∀ v w,(fam (rev m)).Adj v w→¬G.Adj v w)
    (v w : Fin N) (hG : G.Adj v w) (hG' : ¬(toggled G m).Adj v w) :
    (fam m).Adj v w := by
  by_contra h
  exact hG' ((cut_change G m old fresh v w).2 (Or.inl ⟨hG,h⟩))
theorem deleted_witness_endpoint (G : SimpleGraph (Fin N)) (m : Marks N d j)
    (old : fam m≤G) (fresh : ∀ v w,(fam (rev m)).Adj v w→¬G.Adj v w)
    (S : Finset (Fin N)) (v w : Fin N) (hv : v∈S) (hw : w∈S)
    (hG : G.Adj v w) (hG' : ¬(toggled G m).Adj v w) :
    (∃ i,m.root i∈S) ∨ ∃ i k,m.b i k∈S := by
  have H:=old_witness_hit G m old fresh v w hG hG'
  obtain ⟨⟨⟨i,k,b⟩,hp⟩,_⟩ := (SimpleGraph.fromEdgeSet_adj (Set.range (key m))).1 H
  have hL : l m (i,k,b)∈S := by
    rcases Sym2.eq_iff.mp hp with h|h
    · simpa [h.1] using hv
    · simpa [h.1] using hw
  cases b
  · exact Or.inl ⟨i,hL⟩
  · exact Or.inr ⟨i,k,hL⟩

/-- Every deleted old edge (even on an atypical graph or a tuple whose
freshness is not known) has an endpoint among an original root or remote
tail. No spectral or geometry-good hypothesis enters the inverse flux. -/
theorem unrestricted_deleted_endpoint (G : SimpleGraph (Fin N)) (m : Marks N d j)
    (S : Finset (Fin N)) (v w : Fin N) (hv : v∈S) (hw : w∈S)
    (hG : G.Adj v w) (hG' : ¬(toggled G m).Adj v w) :
    (∃ i,m.root i∈S) ∨ ∃ i k,m.b i k∈S := by
  have hc : (SimpleGraph.fromEdgeSet (cut m)).Adj v w := by
    by_contra hn
    apply hG'
    change (G ∆ SimpleGraph.fromEdgeSet (cut m)).Adj v w
    rw [symmDiff_def,SimpleGraph.sup_adj]
    exact Or.inl ⟨hG,hn⟩
  have hkey:=((SimpleGraph.fromEdgeSet_adj (cut m)).1 hc).1
  have atLeft (x y : Fin N) (he : s(v,w)=s(x,y)) : x∈S := by
    rcases Sym2.eq_iff.mp he with h|h
    · simpa only [←h.1] using hv
    · simpa only [←h.2] using hw
  obtain ⟨i,k,hh|hh⟩:=hkey
  · rcases hh with h|h <;> exact Or.inl ⟨i,atLeft _ _ h⟩
  · rcases hh with h|h <;> exact Or.inr ⟨i,k,atLeft _ _ h⟩

theorem changed_chart_hits (G : RegularGraph N d) (t : Coordinates G j)
    (q : Raw N d j→Prop) (S : Finset (Fin N)) (v w : Fin N) (hv : v∈S) (hw : w∈S)
    (hg : G.val.Adj v w) (h' : ¬((starEquiv q ((actualChart N d j).symm ⟨G,t⟩)).val.1.Adj v w)) :
    ¬avoids G S t := by
  intro h
  let s:AcceptedSpace N d j:=(actualChart N d j).symm ⟨G,t⟩
  have hn : ¬(starMove q s).val.1.Adj v w := h'
  unfold starMove at hn
  by_cases H : q s.val ∧ q (flip s.val) ∧ valid (flip s.val)
  · rw [dif_pos H] at hn
    have hhit:=unrestricted_deleted_endpoint G.val (pack G t).val S v w hv hw hg hn
    rcases hhit with ⟨i,hi⟩|⟨i,k,hi⟩
    · exact h.1 i hi
    · exact h.2 i k hi
  · rw [dif_neg H] at hn
    exact hn hg

#print axioms unrestricted_deleted_endpoint
#print axioms changed_chart_hits

#print axioms exact_avoid_probability
#print axioms witness_hit_probability
#print axioms deleted_witness_endpoint
end Vu.DefectActualStarWitness
