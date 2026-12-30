import IntervalProgram
/-! End-to-end interval evaluator semantics at width two. The plan is
independent of the budget and repair mode. -/
namespace Gilbert.WidthProgram
open Gilbert.WidthDecision Gilbert.WidthTwo Gilbert.SPExact Gilbert.SPComplete
open Gilbert.BagDecision Gilbert.BagOrder Gilbert.GraphDecision Gilbert.IntervalProgram
open Gilbert.MergeIntervals Gilbert.Network Gilbert.IntervalCharge Finset SimpleGraph

noncomputable def Records (M : ℕ) (io : Bool) (p : Plan) := ∑ c ∈ range M, (eval io p c).card

def Every (bound : Plan → Prop) : Plan → Prop
  | .blank => bound .blank
  | .edge w h => bound (.edge w h)
  | .par p q => bound (.par p q) ∧ Every bound p ∧ Every bound q
  | .ser p q => bound (.ser p q) ∧ Every bound p ∧ Every bound q

lemma record_bound {M n : ℕ} {P : ℝ → ℕ → Prop} {io : Bool} {p : Plan}
    (a : Certified M n P) (e : Exact io p P) : Records M io p ≤ n*M := by
  obtain ⟨f,F,r,b,built,_,eq,_⟩ := a
  obtain ⟨tab,le⟩ := table_bound built
  calc
    _ = ∑ c ∈ range M, (F.filter (fun t => t.1 = c)).card := by
      apply sum_congr rfl
      intro c h
      have l := mem_range.mp h
      exact (rows tab l (.endAt (ready io p c).2) (ready io p c).1
        (fun x => (eq x c l).trans (e c x).symm)).1
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter F (range M) Prod.fst]
      exact (card_filter_le _ _).trans le

def Realizes (p : Plan) (n : ℕ) (P : Bool → ℝ → ℕ → Prop) :=
  (∀ io, Exact io p (P io)) ∧ (∀ M io, Certified M n (P io)) ∧
    ∀ M io N, n ≤ N → Every (fun t => Records M io t ≤ N*M) p

variable {V : Type*} [DecidableEq V] {A : Finset (Sym2 V)} {S : Finset V}
    {u v : V} {n : ℕ} {w : Sym2 V → ℝ}

theorem compile_plan (t : Net S A u v n) (D : Finset (Sym2 V))
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ D, 0 ≤ w e) :
    ∃ E p, Listing D A w E ∧ Realizes p n (fun io x c => Feas S E u v x c io) := by
  induction t with
  | @tip x y ne =>
    by_cases g : s(x,y) ∈ D
    · let h := hw _ g
      refine ⟨[⟨x,y,w s(x,y)⟩],.edge _ h,⟨?_,by simp,?_⟩,leaf ne h,fun M => leaf_cert M ne h,?_⟩
      · simp [key,g]
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        rfl
      · intro M io N l
        exact (record_bound (leaf_cert M ne h io) (leaf ne h io)).trans (Nat.mul_le_mul_right _ l)
    · refine ⟨[],.blank,⟨by simp [g],by simp,by simp⟩,blank ne,fun M => FreeLeaf.free M ne,?_⟩
      intro M io N l
      exact (record_bound (FreeLeaf.free M ne io) (blank ne io)).trans (Nat.mul_le_mul_right _ l)
  | @par S T A B u v n m l r meet dis il ir =>
    obtain ⟨E,p,a,hp,cp,up⟩ := il
    obtain ⟨F,q,b,hq,cq,uq⟩ := ir
    have hu : u ∈ S ∩ T := by rw [meet]; simp
    have hv : v ∈ S ∩ T := by rw [meet]; simp
    have h : S ∩ T ⊆ {u,v} := by rw [meet]
    have ex := fun io => par (hp io) (hq io) hu hv h (endpoints l a) (endpoints r b)
    have ce : ∀ M io, Certified M (n+m) (fun x c => Feas (S ∪ T) (E++F) u v x c io) :=
      fun M io => par_cert (cp M io) (cq M io) (fun x i => par_iff S T E F u v
        hu hv h (endpoints l a) (endpoints r b) x i io)
    refine ⟨E++F,.par p q,WidthDecision.merge a b dis,ex,ce,?_⟩
    intro M io N k
    exact ⟨(record_bound (ce M io) (ex io)).trans (Nat.mul_le_mul_right _ k),
      up M io N (by omega),uq M io N (by omega)⟩
  | @ser S T A B u v x n m l r meet ne dis il ir =>
    obtain ⟨E,p,a,hp,cp,up⟩ := il
    obtain ⟨F,q,b,hq,cq,uq⟩ := ir
    obtain ⟨hu,hx,ux⟩ := ends l
    obtain ⟨hy,hv,xv⟩ := ends r
    have h : S ∩ T ⊆ {x} := by rw [meet]
    have ex := fun io => ser (hp io) (hq io) hu hx hy hv h ux xv ne (endpoints l a) (endpoints r b)
    have ce : ∀ M io, Certified M (n+m) (fun t c => Feas (S ∪ T) (E++F) u v t c io) :=
      fun M io => ser_cert (cp M io) (cq M io) (fun t i => ser_iff S T E F u x v
        hu hx hy hv h ux xv ne (endpoints l a) (endpoints r b) t i io)
    refine ⟨E++F,.ser p q,WidthDecision.merge a b dis,ex,ce,?_⟩
    intro M io N k
    exact ⟨(record_bound (ce M io) (ex io)).trans (Nat.mul_le_mul_right _ k),
      up M io N (by omega),uq M io N (by omega)⟩

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem evaluator (tw : WidthAtMostTwo G) (hw : ∀ e ∈ G.edgeSet, 1 ≤ w e) :
    ∃ p : Plan, ∀ io,
      (∀ c, Repair G w c io ↔ (eval io p c).Nonempty) ∧
      (∀ M, Every (fun t => Records M io t ≤ (2*Fintype.card V+1)*M) p) := by
  obtain ⟨L,order,allV,allE⟩ := tw
  have h := eliminate order
  rw [allV] at h
  rcases h with ⟨_,empty⟩|e
  · have z : G.edgeFinset = ∅ := subset_empty.mp (empty ▸ allE)
    refine ⟨.blank,?_⟩
    intro io
    constructor
    · intro c
      refine ⟨fun _ => by simp [eval],fun _ => ⟨w,fun a ha =>
        one_pos.trans_le (hw a ha),?_,fun _ _ _ => le_rfl,by simp⟩⟩
      intro x y a
      have m : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr a
      simp [z] at m
    · intro M
      simp [Every,Records,eval]
      exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨A,u,v,n,t,sub,sz⟩ := completion (weaken e allE)
  rw [card_univ] at sz
  obtain ⟨E,p,a,ex,_,up⟩ := compile_plan t G.edgeFinset w
    (fun z hz => zero_le_one.trans (hw z (mem_edgeFinset.mp hz)))
  have input : Input G w E := ⟨a.support.trans (inter_eq_left.mpr sub),a.once,a.wt⟩
  refine ⟨p,fun io => ⟨?_,fun M => up M io _ (by omega)⟩⟩
  intro c
  rw [Disconnected.bridge input hw u v]
  constructor
  · rintro ⟨x,k⟩
    obtain ⟨I,m,_⟩ := (ex io c x).mpr k
    exact ⟨I,m⟩
  · rintro ⟨I,m⟩
    exact ⟨I.l,(ex io c I.l).mp ⟨I,m,left_mem ((ready io p c).1 I m)⟩⟩

end Gilbert.WidthProgram
#print axioms Gilbert.WidthProgram.evaluator
