import SixGraph
/-! Charge each changed edge once, to a port, a local gadget, or one strip. -/
namespace Gilbert.SixTags
open Gilbert.Bivalued Gilbert.SixSite Gilbert.SixGraph SimpleGraph Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {H : SimpleGraph V}

abbrev Label (H : SimpleGraph V) := H.Dart ⊕ V ⊕ Sym2 V

def pair : Y H → Y H → V ⊕ Sym2 V
  | .inl (v,_), .inl (w,_) => if v=w then .inl v else .inr s(v,w)
  | .inl _, .inr (d,_) | .inr (d,_), .inl _ => .inr d.edge
  | .inr (d,_), .inr (e,_) => if d=e then .inr d.edge else .inr s(d.fst,e.fst)

def coarse : Sym2 (Y H) → V ⊕ Sym2 V :=
  Sym2.lift ⟨pair,by
    rintro (⟨v,i⟩|⟨d,b⟩) (⟨w,j⟩|⟨e,c⟩) <;> simp only [pair] <;>
      split_ifs <;> simp_all⟩

noncomputable def tag (L : Layout H) (e : Sym2 (Y H)) : Label H :=
  if h : ∃ d, short L d = e then .inl h.choose else .inr (coarse e)

lemma port (L : Layout H) (d : H.Dart) : tag L (short L d) = .inl d := by
  have m : ∃ e, short L e = short L d := ⟨d,rfl⟩
  rw [tag,dif_pos m]
  have uniq (e : H.Dart) (z : short L e = short L d) : e = d := by
    simp [short,site,A,B] at z
    rcases z with ⟨⟨x,y⟩,_,w⟩|⟨⟨x,y⟩,_,w⟩
    · exact L.inj _ _ x (different _ _ (Or.inl ⟨y,w⟩))
    · exact L.inj _ _ x (different _ _ (Or.inr ⟨y,w⟩))
  exact congrArg Sum.inl (uniq _ m.choose_spec)

lemma private_edge (L : Layout H) (v : V) (i j : X)
    (a : Near i j ∨ i = 0) :
    tag L s(site (v,i),site (v,j)) = .inr (.inl v) := by
  have ne : ¬ ∃ d, short L d = s(site (v,i),site (v,j)) := by
    rintro ⟨d,e⟩
    have h := proper (L.slot d)
    simp [short,site,A,B] at e
    unfold Near at *
    grind
  rw [tag,dif_neg ne]
  change Sum.inr (pair (H:=H) (site (v,i)) (site (v,j))) = _
  simp [pair]

lemma target (L : Layout H) (d : H.Dart) :
    tag L s(site (A L d),site (B L d.symm)) = .inr (.inr d.edge) := by
  have h := d.adj.ne
  rw [tag,dif_neg]
  · change Sum.inr (pair (H:=H) (site (A L d)) (site (B L d.symm))) = _
    simp [pair,A,B,h]; rfl
  · rintro ⟨e,m⟩
    simp [short,site,A,B] at m
    grind

lemma within (L : Layout H) (d : H.Dart) :
    tag L s(site (B L d),inner d false) = .inr (.inr d.edge) ∧
    tag L s(inner d false,inner d true) = .inr (.inr d.edge) ∧
    tag L s(inner d true,site (A L d.symm)) = .inr (.inr d.edge) := by
  simp [tag,short,Gilbert.SixGraph.inner,site,coarse,pair]

lemma count (L : Layout H) (S : Finset (Sym2 (Y H))) :
    let Z := S.image (tag L)
    Z.toLeft.card + Z.toRight.toLeft.card + Z.toRight.toRight.card ≤ S.card := by
  dsimp only
  rw [add_assoc,card_toLeft_add_card_toRight,card_toLeft_add_card_toRight]
  exact card_image_le

end Gilbert.SixTags
#print axioms Gilbert.SixTags.count
