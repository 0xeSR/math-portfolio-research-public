import PlaneRim
/-! Check rows for the central face, port ears, strips and lifted
faces of the source. The unused port slots traverse the exposed rim. -/
namespace Gilbert.PlaneChecks
open Gilbert.SixSite Gilbert.SixGraph Gilbert.PlaneParity Gilbert.PlaneRim
open SimpleGraph
open scoped Classical

variable {V : Type} [LinearOrder V] {H : SimpleGraph V} (L : Layout H)
abbrev mid (d : H.Dart) := Gilbert.SixGraph.inner d

def strand (w : Lab (Y H)) (d : H.Dart) :=
  if d.fst < d.snd then
    w s(site (B L d),mid d false) + w s(mid d false,mid d true) +
      w s(mid d true,site (A L d.symm))
  else w s(site (A L d.symm),site (B L d))

noncomputable def lift (w : Lab (Y H)) (i : Loc V) :=
  if h : i ∈ Set.range (pos L) then strand L w h.choose else border w i

lemma used (w : Lab (Y H)) (d : H.Dart) : lift L w (pos L d) = strand L w d := by
  have h : pos L d ∈ Set.range (pos L) := ⟨d,rfl⟩
  rw [lift,dif_pos h,position L h.choose_spec]

lemma empty (w : Lab (Y H)) (i : Loc V) (a : i ∉ Set.range (pos L)) :
    lift L w i = border w i := dif_neg a

def ear (w : Lab (Y H)) (d : H.Dart) := w (short L d) + border w (pos L d)
def strip (w : Lab (Y H)) (d : H.Dart) :=
  if d.fst < d.snd then strand L w d + strand L w d.symm +
    (w (short L d) + w (short L d.symm)) else 0

abbrev Row (H : SimpleGraph V) (C : Type) := V ⊕ H.Dart ⊕ H.Dart ⊕ C
abbrev cent {H : SimpleGraph V} {C : Type} (v : V) : Row H C := .inl v
abbrev flap {C : Type} (d : H.Dart) : Row H C := .inr (.inl d)
abbrev band {C : Type} (d : H.Dart) : Row H C := .inr (.inr (.inl d))
abbrev outer {H : SimpleGraph V} {C : Type} (c : C) : Row H C := .inr (.inr (.inr c))

variable [Fintype V] {L} {C : Type} (P : Frame L C)

noncomputable def test (w : Lab (Y H)) : Row H C → Bit
  | .inl v => sum7 (data w v)
  | .inr (.inl d) => ear L w d
  | .inr (.inr (.inl d)) => strip L w d
  | .inr (.inr (.inr c)) => check P.colour (lift L w) c

omit [Fintype V] in
lemma strand_add (x y : Lab (Y H)) (d : H.Dart) :
    strand L (x+y) d = strand L x d + strand L y d := by
  unfold strand; split <;> simp only [Pi.add_apply]; abel

omit [Fintype V] [LinearOrder V] in
lemma border_add (x y : Lab (Y H)) (i : Loc V) :
    border (x+y) i = border x i + border y i := by
  rcases i with ⟨v,s⟩
  fin_cases s <;> norm_num [border,rim,data] <;> abel

omit [Fintype V] in
lemma lift_add (x y : Lab (Y H)) : lift L (x+y) = lift L x + lift L y := by
  ext i
  rw [Pi.add_apply]
  unfold lift
  split
  · exact strand_add _ _ _
  · exact border_add _ _ _

theorem linear (x y : Lab (Y H)) (r : Row H C) :
    test P (x+y) r = test P x r + test P y r := by
  rcases r with v|d|d|c
  · simp only [test,sum7,data,Pi.add_apply]; abel
  · simp only [test,ear,border_add,Pi.add_apply]; abel
  · simp only [test,strip,strand_add,Pi.add_apply]; split <;> abel
  · simp only [test,lift_add,add_check]

end Gilbert.PlaneChecks
#print axioms Gilbert.PlaneChecks.linear
