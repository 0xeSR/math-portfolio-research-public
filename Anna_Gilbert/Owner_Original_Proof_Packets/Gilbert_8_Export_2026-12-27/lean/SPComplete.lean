import IntervalExistence
import SPExact
import TableWork

/-! Exact component tables on supplied series-parallel decompositions.
The cost cutoff M is arbitrary. M = number of edges + 1 keeps all budgets. -/
namespace Gilbert.SPComplete
open Gilbert.SPExact Gilbert.IntervalExistence Gilbert.IntervalCharge Gilbert.Network Gilbert.TableWork Finset

variable {V : Type*} [DecidableEq V]

inductive SP : Finset V → List (Edge V) → V → V → Prop where
  | leaf {u v : V} {w : ℝ} (ne : u ≠ v) (pos : 0 ≤ w) :
      SP {u,v} [⟨u,v,w⟩] u v
  | par {S T E F u v} (a : SP S E u v) (b : SP T F u v)
      (hu : u ∈ S ∩ T) (hv : v ∈ S ∩ T) (hi : S ∩ T ⊆ {u,v})
      (e : ∀ x ∈ E, x.a ∈ S ∧ x.b ∈ S) (f : ∀ x ∈ F, x.a ∈ T ∧ x.b ∈ T) :
      SP (S ∪ T) (E ++ F) u v
  | ser {S T E F u m v} (a : SP S E u m) (b : SP T F m v)
      (hu : u ∈ S) (hm : m ∈ S) (hn : m ∈ T) (hv : v ∈ T) (hi : S ∩ T ⊆ {m})
      (um : u ≠ m) (mv : m ≠ v) (uv : u ≠ v)
      (e : ∀ x ∈ E, x.a ∈ S ∧ x.b ∈ S) (f : ∀ x ∈ F, x.a ∈ T ∧ x.b ∈ T) :
      SP (S ∪ T) (E ++ F) u v

def Certified (M n : ℕ) (P : ℝ → ℕ → Prop) : Prop :=
  ∃ f F r w, Built M n f F ∧ Count M n F r w ∧
    (∀ x c, c < M → (f x ≤ c ↔ P x c)) ∧
    (∀ c, c < M → Shape (fun x => f x ≤ c))

lemma minimizer (M : ℕ) (P : ℝ → ℕ → Prop)
    (mono : ∀ x i j, i ≤ j → P x i → P x j) :
    ∃ f : ℝ → ℕ, (∀ x, f x ≤ M) ∧ ∀ x c, c < M → (f x ≤ c ↔ P x c) := by
  classical
  have ex (x : ℝ) : ∃ i, i = M ∨ P x i := ⟨M,Or.inl rfl⟩
  refine ⟨fun x => Nat.find (ex x),fun x => Nat.find_min' (ex x) (.inl rfl),?_⟩
  intro x c hc
  constructor
  · intro h
    rcases Nat.find_spec (ex x) with a|a
    · exact (hc.not_ge (a ▸ h)).elim
    · exact mono x _ _ h a
  · exact fun a => Nat.find_min' (ex x) (.inr a)

lemma split_cost {M : ℕ} {P Q : ℝ → ℕ → Prop} {f g : ℝ → ℕ}
    (a : ∀ x c, c < M → (f x ≤ c ↔ P x c)) (b : ∀ x c, c < M → (g x ≤ c ↔ Q x c))
    (x y : ℝ) {c : ℕ} (hc : c < M) :
    (∃ i j, i+j ≤ c ∧ P x i ∧ Q y j) ↔ f x + g y ≤ c := by
  constructor
  · rintro ⟨i,j,h,p,q⟩
    exact (Nat.add_le_add ((a x i (by omega)).mpr p) ((b y j (by omega)).mpr q)).trans h
  · intro h
    exact ⟨_,_,h,(a x _ (by omega)).mp le_rfl,(b y _ (by omega)).mp le_rfl⟩

lemma leaf_cert (M : ℕ) {u v : V} {w : ℝ} (ne : u ≠ v) (pos : 0 ≤ w) (io : Bool) :
    Certified M 1 (fun x c => Feas {u,v} [⟨u,v,w⟩] u v x c io) := by
  let P := fun (x : ℝ) (c : ℕ) => 0 ≤ x ∧ (x = w ∨ (1 ≤ c ∧ (io = true → w ≤ x)))
  obtain ⟨f,_,e⟩ := minimizer M P (by
    rintro x i j h ⟨p,q|⟨l,k⟩⟩
    · exact ⟨p,.inl q⟩
    · exact ⟨p,.inr ⟨l.trans h,k⟩⟩)
  have band (c : ℕ) (hc : c < M) : ∃ I, ∀ x, f x ≤ c ↔ Mem I x := by
    by_cases z : c = 0
    · refine ⟨⟨w,w,False,pos⟩,?_⟩
      intro x
      rw [e x c hc]
      simp [P,z,Mem]
      constructor
      · rintro ⟨_,rfl⟩; exact ⟨le_rfl,le_rfl⟩
      · rintro ⟨l,r⟩; exact ⟨pos.trans l,le_antisymm r l⟩
    have h : 1 ≤ c := by omega
    cases io
    · refine ⟨⟨0,0,True,le_rfl⟩,?_⟩
      intro x
      rw [e x c hc]
      simp [P,h,Mem]
    · refine ⟨⟨w,0,True,pos⟩,?_⟩
      intro x
      rw [e x c hc]
      simp [P,h,Mem]
      constructor
      · rintro ⟨_,rfl|r⟩
        · exact le_rfl
        · exact r
      · exact fun r => ⟨pos.trans r,.inr r⟩
  have sh : ∀ c, c < M → Shape (fun x => f x ≤ c) := by
    intro c hc
    obtain ⟨I,t⟩ := band c hc
    exact transport (one I) t
  obtain ⟨F,t⟩ := starts sh
  have b : Built M 1 f F := by
    apply Built.leaf t
    rintro ⟨i,x⟩ p ⟨j,y⟩ q (eq : i = j)
    subst j
    obtain ⟨hi,hx,px,sx⟩ := t.valid _ p
    obtain ⟨_,hy,py,sy⟩ := t.valid _ q
    obtain ⟨I,k⟩ := band i hi
    obtain ⟨lx,ux⟩ := (k x).mp px
    obtain ⟨ly,uy⟩ := (k y).mp py
    have J : Joins f i x y := by
      intro z a b
      apply (k z).mpr
      refine ⟨(le_min lx ly).trans a,?_⟩
      exact ux.elim Or.inl (fun X => uy.elim Or.inl (fun Y => .inr (b.trans (max_le X Y))))
    exact Prod.ext rfl (le_antisymm (sx _ hy J) (sy _ hx (join_symm J)))
  exact ⟨_,_,_,_,b,.leaf b,fun x c h => (e x c h).trans (leaf_iff u v ne w x c io).symm,sh⟩

lemma par_cert {M n m : ℕ} {P Q R : ℝ → ℕ → Prop}
    (A : Certified M n P) (B : Certified M m Q)
    (eq : ∀ x c, R x c ↔ ∃ i j, i+j ≤ c ∧ P x i ∧ Q x j) :
    Certified M (n+m) R := by
  obtain ⟨f,F,r,w,bf,cf,ef,sf⟩ := A
  obtain ⟨g,G,u,v,bg,cg,eg,sg⟩ := B
  let h := fun x => min M (f x + g x)
  have rule (x : ℝ) (c : ℕ) (hc : c < M) : h x ≤ c ↔ f x + g x ≤ c := by
    simp [h,hc.not_ge]
  have sh : ∀ c, c < M → Shape (fun x => h x ≤ c) := by
    intro c hc
    apply transport (family (range (c+1)) (fun i x => f x ≤ i ∧ g x ≤ c-i)
      (fun i hi => intersect (sf i (by have := mem_range.mp hi; omega)) (sg _ (by omega))))
    intro x
    rw [rule x c hc]
    constructor
    · exact fun a => ⟨f x,mem_range.mpr (by omega),le_rfl,by omega⟩
    · rintro ⟨i,hi,p,q⟩
      have := mem_range.mp hi
      omega
  obtain ⟨H,t⟩ := starts sh
  have b := Built.parallel bf bg t (fun _ => rfl)
  refine ⟨_,_,_,_,b,.merge cf cg b,?_,sh⟩
  intro x c hc
  rw [eq,rule x c hc,split_cost ef eg x x hc]

lemma ser_cert {M n m : ℕ} {P Q R : ℝ → ℕ → Prop}
    (A : Certified M n P) (B : Certified M m Q)
    (eq : ∀ t c, R t c ↔ ∃ x y i j, i+j ≤ c ∧ 0 ≤ x ∧ 0 ≤ y ∧ x ≤ y+t ∧
      y ≤ x+t ∧ t ≤ x+y ∧ P x i ∧ Q y j) :
    Certified M (n+m) R := by
  obtain ⟨f,F,r,w,bf,cf,ef,sf⟩ := A
  obtain ⟨g,G,u,v,bg,cg,eg,sg⟩ := B
  obtain ⟨h,cap,e⟩ := minimizer M R (by
    intro z i j ij
    rw [eq,eq]
    rintro ⟨x,y,a,b,k,t⟩
    exact ⟨x,y,a,b,k.trans ij,t⟩)
  have rule (z : ℝ) (c : ℕ) (hc : c < M) :
      h z ≤ c ↔ ∃ x y, Tri x y z ∧ f x + g y ≤ c := by
    rw [e z c hc,eq]
    constructor
    · rintro ⟨x,y,i,j,ij,a,b,d,k,l,p,q⟩
      exact ⟨x,y,⟨a,b,by linarith,d,k,l⟩,(split_cost ef eg x y hc).mp ⟨i,j,ij,p,q⟩⟩
    · rintro ⟨x,y,⟨a,b,_,d,k,l⟩,s⟩
      obtain ⟨i,j,ij,p,q⟩ := (split_cost ef eg x y hc).mpr s
      exact ⟨x,y,i,j,ij,a,b,d,k,l,p,q⟩
  have sh : ∀ c, c < M → Shape (fun z => h z ≤ c) := by
    intro c hc
    apply transport (family (range (c+1))
      (fun i z => ∃ x y, f x ≤ i ∧ g y ≤ c-i ∧ Tri x y z)
      (fun i hi => series (sf i (by have := mem_range.mp hi; omega)) (sg _ (by omega))))
    intro z
    rw [rule z c hc]
    constructor
    · rintro ⟨x,y,t,l⟩
      exact ⟨f x,mem_range.mpr (by omega),x,y,le_rfl,by omega,t⟩
    · rintro ⟨i,hi,x,y,p,q,t⟩
      have := mem_range.mp hi
      exact ⟨x,y,t,by omega⟩
  obtain ⟨H,t⟩ := starts sh
  have b : Built M (n+m) h H := by
    refine Built.series bf bg t ?_ (fun z _ l => (rule z _ l).mp le_rfl)
    intro x y z tr
    rcases lt_or_ge (f x + g y) M with l|l
    · exact (rule z _ l).mpr ⟨x,y,tr,le_rfl⟩
    · exact (cap z).trans l
  exact ⟨_,_,_,_,b,.merge cf cg b,e,sh⟩

theorem certified {S : Finset V} {E u v} (a : SP S E u v) (M : ℕ) (io : Bool) :
    Certified M E.length (fun x c => Feas S E u v x c io) := by
  induction a with
  | leaf ne pos => exact leaf_cert M ne pos io
  | par _ _ hu hv hi e f l r =>
    rw [List.length_append]
    exact par_cert l r (fun x c => par_iff _ _ _ _ _ _ hu hv hi e f x c io)
  | ser _ _ hu hm hn hv hi um mv uv e f l r =>
    rw [List.length_append]
    exact ser_cert l r (fun x c => ser_iff _ _ _ _ _ _ _ hu hm hn hv hi um mv uv e f x c io)

theorem bounded_decision {S : Finset V} {E u v} (a : SP S E u v) (M : ℕ) (io : Bool) :
    ∃ f F r w, Built M E.length f F ∧ Count M E.length F r w ∧
      F.card ≤ E.length*M ∧ r ≤ E.length^2*M ∧ 2*w ≤ E.length*(E.length-1)*M^2 ∧
      (∀ c, c < M → (∀ x, f x ≤ c ↔ Feas S E u v x c io) ∧
        ((∃ x, Feas S E u v x c io) ↔ ∃ x, (c,x) ∈ F)) := by
  obtain ⟨f,F,r,w,b,k,e,sh⟩ := certified a M io
  obtain ⟨_,rows,recs,_⟩ := totals k
  have tab := (table_bound b).1
  refine ⟨_,_,_,_,b,k,rows,recs,pair_attempts k,?_⟩
  intro c hc
  refine ⟨fun x => e x c hc,?_⟩
  constructor
  · rintro ⟨x,h⟩
    have l := (e x c hc).mpr h
    obtain ⟨_,s⟩ := sh c hc
    obtain ⟨I,_,m⟩ := (s x).mp l
    obtain ⟨y,p,_⟩ := tab.covers c hc x (I.pos.trans m.1) l
    exact ⟨y,p⟩
  · rintro ⟨x,p⟩
    exact ⟨x,(e x c hc).mp (tab.valid _ p).2.2.1⟩

end Gilbert.SPComplete
#print axioms Gilbert.SPComplete.bounded_decision
