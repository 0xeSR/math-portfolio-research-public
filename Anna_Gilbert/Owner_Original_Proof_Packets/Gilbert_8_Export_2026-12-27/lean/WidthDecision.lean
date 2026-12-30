import WidthTwo
import FreeLeaf
import Disconnected

/-! Q3 from a width-two elimination order, for arbitrary components.
Every leaf in the completion is either an original edge or a free factor. -/
namespace Gilbert.WidthDecision
open Gilbert.GraphDecision Gilbert.WidthTwo Gilbert.SPComplete Gilbert.SPExact
open Gilbert.Network Gilbert.TableWork Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {D A B : Finset (Sym2 V)} {S : Finset V}
    {u v : V} {n : ℕ} {w : Sym2 V → ℝ} {E F : List (Edge V)}

structure Listing (D A : Finset (Sym2 V)) (w : Sym2 V → ℝ) (E : List (Edge V)) : Prop where
  support : (E.map key).toFinset = D ∩ A
  once : (E.map key).Nodup
  wt : ∀ e ∈ E, e.w = w (key e)

lemma endpoints (t : Net S A u v n) (a : Listing D A w E) :
    ∀ e ∈ E, e.a ∈ S ∧ e.b ∈ S := by
  intro e he
  have k : key e ∈ D ∩ A := by
    rw [← a.support,List.mem_toFinset]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have h := inside t (a:=e.a) (b:=e.b) (mem_inter.mp k).2
  exact ⟨h.1,h.2.1⟩

lemma merge (a : Listing D A w E) (b : Listing D B w F) (dis : Disjoint A B) :
    Listing D (A ∪ B) w (E ++ F) := by
  constructor
  · rw [List.map_append,List.toFinset_append,a.support,b.support,inter_union_distrib_left]
  · rw [List.map_append,List.nodup_append]
    refine ⟨a.once,b.once,?_⟩
    intro e he d hf eq; subst d
    have x := List.mem_toFinset.mpr he
    have y := List.mem_toFinset.mpr hf
    rw [a.support] at x
    rw [b.support] at y
    exact disjoint_left.mp dis (mem_inter.mp x).2 (mem_inter.mp y).2
  · intro e he
    exact (List.mem_append.mp he).elim (a.wt e) (b.wt e)

theorem assemble (t : Net S A u v n) (D : Finset (Sym2 V))
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ D, 0 ≤ w e) (M : ℕ) (io : Bool) :
    ∃ E, Listing D A w E ∧ Certified M n (fun x c => Feas S E u v x c io) := by
  induction t with
  | @tip x y ne =>
    by_cases g : s(x,y) ∈ D
    · refine ⟨[⟨x,y,w s(x,y)⟩],⟨?_,by simp,?_⟩,leaf_cert M ne (hw _ g) io⟩
      · simp [key,g]
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        rfl
    · exact ⟨[],⟨by simp [g],by simp,by simp⟩,FreeLeaf.free M ne io⟩
  | @par S T A B u v n m l r meet dis il ir =>
    obtain ⟨E,a,c⟩ := il
    obtain ⟨F,b,d⟩ := ir
    exact ⟨E++F,merge a b dis,par_cert c d (fun x i => par_iff S T E F u v
      (by rw [meet]; simp) (by rw [meet]; simp) (by rw [meet])
      (endpoints l a) (endpoints r b) x i io)⟩
  | @ser S T A B u v x n m l r meet ne dis il ir =>
    obtain ⟨E,a,c⟩ := il
    obtain ⟨F,b,d⟩ := ir
    obtain ⟨hu,hx,ux⟩ := ends l
    obtain ⟨hy,hv,xv⟩ := ends r
    exact ⟨E++F,merge a b dis,ser_cert c d (fun t i => ser_iff S T E F u x v
      hu hx hy hv (by rw [meet]) ux xv ne (endpoints l a) (endpoints r b) t i io)⟩

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem decision (tw : Elim univ G.edgeFinset) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) (io : Bool) :
    let M := G.edgeFinset.card + 1
    ∃ n f F r b, n + 3 = 2*Fintype.card V ∧ Built M n f F ∧ Count M n F r b ∧
      F.card ≤ n*M ∧ r ≤ n^2*M ∧ 2*b ≤ n*(n-1)*M^2 ∧
      ∀ c < M, (Repair G w c io ↔ ∃ t, (c,t) ∈ F) := by
  let M := G.edgeFinset.card + 1
  obtain ⟨A,u,v,n,t,sub,size⟩ := completion tw
  rw [card_univ] at size
  obtain ⟨E,a,f,F,r,b,built,count,e,sh⟩ := assemble t G.edgeFinset w
    (fun z hz => zero_le_one.trans (hw z (mem_edgeFinset.mp hz))) M io
  have input : Input G w E := ⟨a.support.trans (inter_eq_left.mpr sub),a.once,a.wt⟩
  obtain ⟨_,rows,recs,_⟩ := totals count
  have tab := (table_bound built).1
  refine ⟨n,f,F,r,b,size,built,count,rows,recs,pair_attempts count,?_⟩
  intro c hc
  rw [Disconnected.bridge input hw u v]
  constructor
  · rintro ⟨x,h⟩
    have l := (e x c hc).mpr h
    obtain ⟨_,s⟩ := sh c hc
    obtain ⟨I,_,m⟩ := (s x).mp l
    obtain ⟨y,p,_⟩ := tab.covers c hc x (I.pos.trans m.1) l
    exact ⟨y,p⟩
  · rintro ⟨x,p⟩
    exact ⟨x,(e x c hc).mp (tab.valid _ p).2.2.1⟩

end Gilbert.WidthDecision
#print axioms Gilbert.WidthDecision.decision
