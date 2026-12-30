import R196ChartDomain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R196Graft
open GilbertSix R196Incidence R196ChartDomain Lean.Grind
variable {N M : Nat} {K : Type}
variable [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

inductive Code (N M : Nat) (K : Type)
| loc (v : Fin N) (p : R196Local.Bary K)
| strip (e : Fin M) (p : K×K)

def domain : Code N M K → Prop
| .loc _ p => triangle p
| .strip _ p => cylinder p

def vertexCode : V N M → Code N M K
| .loc v i => .loc v (R196Local.pos i)
| .mid e i => .strip e (if i=0 then R196Strip.pos .m0 else R196Strip.pos .m1)

def edgeCode (H : Host N M) (e : E N M) (t : K) : Code N M K :=
  match e with
  | .chain v i => .loc v (R196Local.point (chainLabel i) t)
  | .heavy v => .loc v (R196Local.point .heavy t)
  | .port e r => .loc (H.atVertex e r) (R196Local.point (portLabel (H.port e r)) t)
  | .strip1 e => .strip e (R196Strip.point .u0 t)
  | .strip2 e => .strip e (R196Strip.point .u1 t)
  | .strip3 e => .strip e (R196Strip.point .u2 t)
  | .stripHeavy e => .strip e (R196Strip.point .heavy t)

theorem edgeCode_cases (H : Host N M) (e : E N M) :
    (∃ v l, localAt H e=some (v,l) ∧ ∀ t : K, edgeCode H e t=Code.loc v (R196Local.point l t)) ∨
    (∃ f s, e=R196Strip.edge f s ∧ ∀ t : K, edgeCode H e t=Code.strip f (R196Strip.point s t)) := by
  cases e with
  | chain v i => exact Or.inl ⟨v,chainLabel i,rfl,fun _ => rfl⟩
  | heavy v => exact Or.inl ⟨v,.heavy,rfl,fun _ => rfl⟩
  | port e r => exact Or.inl ⟨H.atVertex e r,portLabel (H.port e r),rfl,fun _ => rfl⟩
  | strip1 f => exact Or.inr ⟨f,.u0,rfl,fun _ => rfl⟩
  | strip2 f => exact Or.inr ⟨f,.u1,rfl,fun _ => rfl⟩
  | strip3 f => exact Or.inr ⟨f,.u2,rfl,fun _ => rfl⟩
  | stripHeavy f => exact Or.inr ⟨f,.heavy,rfl,fun _ => rfl⟩

theorem vertex_domain (v : V N M) : domain (vertexCode (K:=K) v) := by
  cases v with
  | loc v i => exact vertex_triangle i
  | mid e i =>
    have hi : i=0∨i=1 := by omega
    rcases hi with h|h <;> subst i
    · exact mid0_cylinder
    · exact mid1_cylinder

theorem edge_domain (H : Host N M) (e : E N M) (t : K) (h0 : 0<t) (h1 : t<1) :
    domain (edgeCode H e t) := by
  rcases edgeCode_cases (K:=K) H e with ⟨v,l,hl,hc⟩|⟨f,s,hs,hc⟩
  · rw [hc]
    exact local_point_triangle l t (by grind) (by grind)
  · rw [hc]
    exact strip_point_cylinder s t h0 h1

theorem vertexCode_injective (u v : V N M) (h : vertexCode (K:=K) u=vertexCode v) : u=v := by
  cases u with
  | loc a i =>
    cases v with
    | loc b j =>
      simp [vertexCode] at h
      obtain ⟨rfl,hh⟩ := h
      rw [R196Local.pos_injective _ _ hh]
    | mid e i => simp [vertexCode] at h
  | mid a i =>
    cases v with
    | loc v j => simp [vertexCode] at h
    | mid b j =>
      simp [vertexCode] at h
      obtain ⟨rfl,hh⟩ := h
      have hi : i=0∨i=1 := by omega
      have hj : j=0∨j=1 := by omega
      rcases hi with hi|hi <;> rcases hj with hj|hj <;> subst i <;> subst j
      · rfl
      · have hne := R196Strip.pos_injective R196Strip.SV.m0 R196Strip.SV.m1 hh
        contradiction
      · have hne := R196Strip.pos_injective R196Strip.SV.m1 R196Strip.SV.m0 hh
        contradiction
      · rfl

theorem edgeCode_injective (H : Host N M) (e f : E N M) (t u : K)
    (ht0 : 0<t) (ht1 : t<1) (hu0 : 0<u) (hu1 : u<1)
    (h : edgeCode H e t=edgeCode H f u) : e=f ∧ t=u := by
  rcases edgeCode_cases (K:=K) H e with ⟨v,l,hl,hc⟩|⟨a,s,hs,hc⟩ <;>
  rcases edgeCode_cases (K:=K) H f with ⟨v',l',hl',hc'⟩|⟨b,s',hs',hc'⟩
  · rw [hc,hc'] at h
    simp at h
    obtain ⟨rfl,hh⟩ := h
    by_cases he : l=l'
    · subst l'
      exact ⟨localAt_unique H e f v l hl hl',local_parameter_inj l t u hh⟩
    · exact False.elim (R196Local.open_segment_disjoint l l' t u he ht0 ht1 hu0 hu1 hh)
  · rw [hc,hc'] at h; contradiction
  · rw [hc,hc'] at h; contradiction
  · rw [hc,hc'] at h
    simp at h
    obtain ⟨rfl,hh⟩ := h
    by_cases he : s=s'
    · subst s'
      exact ⟨hs.trans hs'.symm,strip_parameter_inj s t u hh⟩
    · exact False.elim (R196Strip.no_cross s s' t u he ht0 ht1 hu0 hu1 hh)

theorem vertexCode_ne_open (H : Host N M) (v : V N M) (e : E N M) (t : K)
    (h0 : 0<t) (h1 : t<1) : vertexCode v ≠ edgeCode H e t := by
  intro h
  rcases edgeCode_cases (K:=K) H e with ⟨a,l,hl,hc⟩|⟨f,s,hs,hc⟩
  · rw [hc] at h
    cases v with
    | loc b i =>
      simp [vertexCode] at h
      exact R196Local.no_vertex_in_open_segment l i t h0 h1 h.2
    | mid e i => simp [vertexCode] at h
  · rw [hc] at h
    cases v with
    | loc b i => simp [vertexCode] at h
    | mid e i =>
      simp [vertexCode] at h
      have hi : i=0∨i=1 := by omega
      rcases hi with hi|hi <;> subst i
      · exact R196Strip.no_vertex_on_open s .m0 t h0 h1 h.2
      · exact R196Strip.no_vertex_on_open s .m1 t h0 h1 h.2

structure Charts (H : Host N M) (K P : Type)
    [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] where
  localMap : Fin N → R196Local.Bary K → P
  stripMap : Fin M → K×K → P
  localInj : ∀ v p q, triangle p → triangle q → localMap v p=localMap v q → p=q
  stripInj : ∀ e p q, cylinder p → cylinder q → stripMap e p=stripMap e q → p=q
  localSep : ∀ v w p q, v≠w → triangle p → triangle q → localMap v p≠localMap w q
  stripSep : ∀ e f p q, e≠f → cylinder p → cylinder q → stripMap e p≠stripMap f q
  mixedSep : ∀ v e p q, triangle p → cylinder q → localMap v p≠stripMap e q
  seamA : ∀ e, stripMap e (R196Strip.pos .A)=localMap (H.atVertex e false) (R196Local.pos (A (H.port e false)))
  seamB : ∀ e, stripMap e (R196Strip.pos .B)=localMap (H.atVertex e false) (R196Local.pos (B (H.port e false)))
  seamAp : ∀ e, stripMap e (R196Strip.pos .Ap)=localMap (H.atVertex e true) (R196Local.pos (A (H.port e true)))
  seamBp : ∀ e, stripMap e (R196Strip.pos .Bp)=localMap (H.atVertex e true) (R196Local.pos (B (H.port e true)))

variable {P : Type} {H : Host N M}

def eval (C : Charts H K P) : Code N M K → P
| .loc v p => C.localMap v p
| .strip e p => C.stripMap e p

theorem eval_inj_on_domain (C : Charts H K P) (a b : Code N M K)
    (ha : domain a) (hb : domain b) (h : eval C a=eval C b) : a=b := by
  cases a with
  | loc v p =>
    cases b with
    | loc w q =>
      by_cases he : v=w
      · subst w
        have hp := C.localInj v p q ha hb h
        subst q; rfl
      · exact False.elim (C.localSep v w p q he ha hb h)
    | strip e q => exact False.elim (C.mixedSep v e p q ha hb h)
  | strip e p =>
    cases b with
    | loc v q => exact False.elim (C.mixedSep v e q p hb ha h.symm)
    | strip f q =>
      by_cases he : e=f
      · subst f
        have hp := C.stripInj e p q ha hb h
        subst q; rfl
      · exact False.elim (C.stripSep e f p q he ha hb h)

def vertexMap (C : Charts H K P) (v : V N M) : P := eval C (vertexCode v)
def edgeMap (C : Charts H K P) (e : E N M) (t : K) : P := eval C (edgeCode H e t)

theorem vertexMap_injective (C : Charts H K P) (u v : V N M) (h : vertexMap C u=vertexMap C v) : u=v :=
    vertexCode_injective u v (eval_inj_on_domain C _ _ (vertex_domain u) (vertex_domain v) h)

theorem edgeMap_open_injective (C : Charts H K P) (e f : E N M) (t u : K)
    (ht0 : 0<t) (ht1 : t<1) (hu0 : 0<u) (hu1 : u<1)
    (h : edgeMap C e t=edgeMap C f u) : e=f ∧ t=u :=
  edgeCode_injective H e f t u ht0 ht1 hu0 hu1
    (eval_inj_on_domain C _ _ (edge_domain H e t ht0 ht1) (edge_domain H f u hu0 hu1) h)

theorem vertexMap_ne_open (C : Charts H K P) (v : V N M) (e : E N M) (t : K)
    (h0 : 0<t) (h1 : t<1) : vertexMap C v ≠ edgeMap C e t := by
  intro h
  exact vertexCode_ne_open H v e t h0 h1
    (eval_inj_on_domain C _ _ (vertex_domain v) (edge_domain H e t h0 h1) h)

theorem strip_vertex_agrees (C : Charts H K P) (e : Fin M) (s : R196Strip.SV) :
    C.stripMap e (R196Strip.pos s)=vertexMap C (R196Strip.vertex H e s) := by
  cases s with
  | A => exact C.seamA e
  | B => exact C.seamB e
  | Ap => exact C.seamAp e
  | Bp => exact C.seamBp e
  | m0 => rfl
  | m1 => rfl

theorem edgeMap_source (C : Charts H K P) (e : E N M) :
    edgeMap C e 0=vertexMap C (GilbertSix.ends H e).1 := by
  rcases edgeCode_cases (K:=K) H e with ⟨v,l,hl,hc⟩|⟨f,s,hs,hc⟩
  · unfold edgeMap
    rw [hc,local_point_zero,localAt_ends H e v l hl]
    rfl
  · unfold edgeMap
    rw [hc,strip_point_zero,hs,R196Strip.actual_edge_ends]
    exact strip_vertex_agrees C f (R196Strip.ends s).1

theorem edgeMap_target (C : Charts H K P) (e : E N M) :
    edgeMap C e 1=vertexMap C (GilbertSix.ends H e).2 := by
  rcases edgeCode_cases (K:=K) H e with ⟨v,l,hl,hc⟩|⟨f,s,hs,hc⟩
  · unfold edgeMap
    rw [hc,local_point_one,localAt_ends H e v l hl]
    rfl
  · unfold edgeMap
    rw [hc,strip_point_one,hs,R196Strip.actual_edge_ends]
    exact strip_vertex_agrees C f (R196Strip.ends s).2

theorem chart_graft_embedding (C : Charts H K P) :
    (∀ u v, vertexMap C u=vertexMap C v → u=v) ∧
    (∀ e, edgeMap C e 0=vertexMap C (GilbertSix.ends H e).1 ∧
          edgeMap C e 1=vertexMap C (GilbertSix.ends H e).2) ∧
    (∀ e f t u, 0<t → t<1 → 0<u → u<1 → edgeMap C e t=edgeMap C f u → e=f ∧ t=u) ∧
    (∀ v e t, 0<t → t<1 → vertexMap C v≠edgeMap C e t) :=
  ⟨vertexMap_injective C,fun e => ⟨edgeMap_source C e,edgeMap_target C e⟩,
    edgeMap_open_injective C,vertexMap_ne_open C⟩

#print axioms edgeCode_cases
#print axioms vertex_domain
#print axioms edge_domain
#print axioms vertexCode_injective
#print axioms edgeCode_injective
#print axioms vertexCode_ne_open
#print axioms eval_inj_on_domain
#print axioms vertexMap_injective
#print axioms edgeMap_open_injective
#print axioms vertexMap_ne_open
#print axioms strip_vertex_agrees
#print axioms edgeMap_source
#print axioms edgeMap_target
#print axioms chart_graft_embedding
end R196Graft

