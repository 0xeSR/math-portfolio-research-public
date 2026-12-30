import SandpileBurn
set_option warningAsError true
namespace R188JunctionBurn
open SandpileBurn
noncomputable local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Even without any local height bound at the exceptional vertex, an anchored
    boundary cycle with all other occupied vertices ordinary is clear off it. -/
theorem cycle_weak_clean (u:Pt→Int)(Y:Pt→Prop)(h:Rule u Y)(C:Cycle)
    (hord:∀i,1≤i→i<C.n→Y (C.v i)→2≤lap u (C.v i))
    (hanchor:∃i,i<C.n∧¬Y (C.v i)) : ∀i,1≤i→i<C.n→¬Y (C.v i) := by
  have hstep : ∀i,1≤i→i<C.n→Y (C.v i)→Y (C.v (i-1))∧Y (C.v ((i+1)%C.n)) := by
    intro i hi hj hy
    have hP:=C.prev i hj
    rw [if_neg (by omega:i≠0)] at hP
    exact ⟨forced_all u Y h _ _ hy (hord i hi hj hy) hP,forced_all u Y h _ _ hy (hord i hi hj hy) (C.next i hj)⟩
  have down : ∀i,1≤i→i<C.n→Y (C.v i)→Y (C.v 1) := by
    intro i; induction i with
    | zero=>omega
    | succ i ih=>
      intro hi hj hy
      by_cases hz:i=0
      · subst i;exact hy
      · exact ih (by omega) (by omega) (hstep (i+1) hi hj hy).1
  intro i hi hj hy
  have h1:=down i hi hj hy
  have h0:= (hstep 1 (by omega) (by have hh:=C.size;omega) h1).1
  have hall : ∀i,i<C.n→Y (C.v i) := by
    intro i;induction i with
    | zero=>intro _;exact h0
    | succ i ih=>
      intro hi
      by_cases hz:i=0
      · subst i;exact h1
      · have h2:=(hstep i (by omega) (by omega) (ih (by omega))).2
        rw [Nat.mod_eq_of_lt hi] at h2
        exact h2
  obtain ⟨j,hj,hnot⟩:=hanchor
  exact hnot (hall j hj)

/-- The actual mildest exceptional junction has lap u = 0 (delta=-1).
    Three missing, distinct lattice neighbors necessarily exclude it. -/
theorem three_missing_clear (u:Pt→Int)(Y:Pt→Prop)(h:Rule u Y)(p a b c:Pt)
    (hl:0≤lap u p)(ha:Nbr p a)(hb:Nbr p b)(hc:Nbr p c)
    (hab:a≠b)(hac:a≠c)(hbc:b≠c)(hna:¬Y a)(hnb:¬Y b)(hnc:¬Y c) : ¬Y p := by
  intro hp
  have hr:=h p hp
  unfold missing at hr
  have hE:=miss_nonneg Y (east p);have hW:=miss_nonneg Y (west p)
  have hN:=miss_nonneg Y (north p);have hS:=miss_nonneg Y (south p)
  have hma:=miss_no Y a hna; have hmb:=miss_no Y b hnb;have hmc:=miss_no Y c hnc
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;> rcases hc with hc|hc|hc|hc <;> subst a <;> subst b <;> subst c <;> first | contradiction | omega

/-- Two weak-clean unit squares sharing an edge at the marked junction, as in
    the descending string induction, exclude that junction itself. -/
theorem adjacent_weak_squares (u:Pt→Int)(Y:Pt→Prop)(h:Rule u Y)(p:Pt)
    (hl:0≤lap u p)(ha:¬Y (east p))(hb:¬Y (north p))(hc:¬Y (south p)) : ¬Y p := by
  apply three_missing_clear u Y h p (east p) (north p) (south p) hl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · intro he;have hh:=congrArg Prod.fst he; simp [east,north] at hh;omega
  · intro he;have hh:=congrArg Prod.fst he; simp [east,south] at hh;omega
  · intro he;have hh:=congrArg Prod.snd he; simp [north,south] at hh;omega
  · exact ha
  · exact hb
  · exact hc

#print axioms cycle_weak_clean
#print axioms three_missing_clear
#print axioms adjacent_weak_squares
end R188JunctionBurn
