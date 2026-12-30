import SixSite
import Disconnected
import LightPaths
namespace Gilbert.SixGraph
open Gilbert.Bivalued Gilbert.SixSite SimpleGraph Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {H : SimpleGraph V}
abbrev Y (H : SimpleGraph V) := (V × X) ⊕ (H.Dart × Bool)
abbrev site (p : V × X) : Y H := Sum.inl p
abbrev inner (d : H.Dart) (b : Bool) : Y H := Sum.inr (d,b)

inductive Edge (L : Layout H) : Y H → Y H → Prop
  | chain (v : V) (i : Fin 6) : Edge L (site (v,i.castSucc)) (site (v,i.succ))
  | port (d : H.Dart) : Edge L (site (A L d)) (site (B L d))
  | localH (v : V) : Edge L (site (v,0)) (site (v,6))
  | start (d : H.Dart) (h : d.fst < d.snd) : Edge L (site (B L d)) (inner d false)
  | middle (d : H.Dart) (h : d.fst < d.snd) : Edge L (inner d false) (inner d true)
  | finish (d : H.Dart) (h : d.fst < d.snd) : Edge L (inner d true) (site (A L d.symm))
  | globalH (d : H.Dart) (h : d.fst < d.snd) : Edge L (site (A L d)) (site (B L d.symm))

lemma distinct {L : Layout H} {x y : Y H} (e : Edge L x y) : x ≠ y := by
  cases e with
  | chain v i => fin_cases i <;> simp [site]
  | port d => simp [site,A,B,(proper (L.slot d)).1]
  | globalH d h => simp [site,A,B,h.ne]
  | _ => simp [site,inner]

def graph (L : Layout H) : SimpleGraph (Y H) where
  Adj a b := Edge L a b ∨ Edge L b a
  symm _ _ := Or.symm
  loopless := fun _ h => distinct (h.elim id id) rfl

def heavy : Y H → Y H → Prop
  | .inl (v,i), .inl (w,j) => v ≠ w ∨ (i=0 ∧ j=6) ∨ (i=6 ∧ j=0)
  | _,_ => False

noncomputable def wt : Sym2 (Y H) → ℝ :=
  Sym2.lift ⟨fun a b => if heavy a b then 6 else 1,by
    intro a b
    have h : heavy a b ↔ heavy b a := by
      cases a <;> cases b <;> simp [heavy]; grind
    simp only [h]⟩

omit [LinearOrder V] in
lemma read (x y : Y H) : wt s(x,y) = if heavy x y then 6 else 1 := rfl

omit [LinearOrder V] in
lemma chainVal (v : V) (i : Fin 6) :
    wt (H:=H) s(site (v,i.castSucc),site (v,i.succ)) = 1 := by
  rw [read,if_neg]
  fin_cases i <;> simp [heavy]

omit [LinearOrder V] in
lemma portVal (L : Layout H) (d : H.Dart) :
    wt (H:=H) s(site (A L d),site (B L d)) = 1 := by
  rw [read,if_neg]
  have a := (proper (L.slot d)).2.2
  simp [heavy,A,B,a.1,a.2]

omit [LinearOrder V] in
lemma values (e : Sym2 (Y H)) : wt e = 1 ∨ wt e = 6 := by
  induction e using Sym2.ind with
  | _ a b => rw [read]; split <;> simp

def short (L : Layout H) (d : H.Dart) : Sym2 (Y H) := s(site (A L d),site (B L d))
def central (v : V) : Sym2 (Y H) := s(site (v,0),site (v,1))
def support (L : Layout H) (P : Ports H) (U : Finset V) :=
  P.image (short L) ∪ U.image (central (H:=H))

lemma cardinality (L : Layout H) (P : Ports H) (U : Finset V) :
    (support L P U).card ≤ P.card + U.card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end Gilbert.SixGraph
#print axioms Gilbert.SixGraph.values
