import JointStrict
import PrefixPruning
import OffsetCount

/-! The extremal conclusions of Lemma 2 for a normalized suffix.
The endpoint is immediately before the second switch. -/
namespace Gilbert.JointExtremum
open Gilbert.TraceCaps Gilbert.TraceLink Gilbert.Replacement Gilbert.JointRun
open Gilbert.JointThreshold Gilbert.JointStrict

variable {n : ℕ} {o : Order3} {K A B w H : ℝ} {p : ℕ → State} {a : ℕ → Action}

def pastD (K : ℝ) (e : Slot) (p : ℕ → State) (a : ℕ → Action) : ℕ → Slot → Prop
  | 0 => fun i => i ≠ e
  | t+1 => fun i => cleanD (K:=K) (p t) (p (t+1)) (pastD K e p a t) i (a t)

def pastR (p : ℕ → State) (a : ℕ → Action) : ℕ → Slot → Prop
  | 0 => fun _ => True
  | t+1 => fun i => cleanR (p t) (p (t+1)) (pastR p a t) i (a t)

def form (o : Order3) (A B w H : ℝ) (x : State) :=
  x.d o.x = A ∧ x.d o.y = A+w ∧ x.d o.z = w ∧
  x.r o.x = B ∧ x.r o.y = B-w ∧ x.r o.z = H

def options (o : Order3) (w h : ℝ) (T : Finset State) (x y : ℝ) :=
  ∃ q ∈ T, ∃ z ≤ h, form o x y w z q

structure History (n : ℕ) (o : Order3) (K A B w H : ℝ)
    (p : ℕ → State) (a : ℕ → Action) (T : ℕ → Finset State) : Prop where
  run : Run n o K A w H p a
  start : form o A B w H (p 0)
  nonneg : ∀ t, t ≤ n → ∀ i, 0 ≤ (p t).r i
  mem : p 0 ∈ T 0
  next : ∀ t, t < n → ∀ q ∈ T t, Pass q (a t) →
    ∃ Q ∈ T (t+1), Equations K q Q (a t)
  last : PrefixPruning.Best (T n) (p n)
  d : pastD K o.z p a n o.y
  r : pastR p a n o.y
  pos : 0 < (p n).r o.y

variable {T : ℕ → Finset State}

lemma extremal (r : History n o K A B w H p a T) (u : ℕ → ℝ)
    (safe : ∀ t, t < n → Safe (u t) (a t))
    (adv : ∀ t, t < n → u (t+1) = advance o.z (u t) (a t)) (ex : u n = 0)
    {x y : ℝ} (m : options o w (u 0) (T 0) x y) (ax : A ≤ x) (yb : y ≤ B) :
    A = x ∧ y = B := by
  obtain ⟨q,m,z,l,f⟩ := m
  have stay : ∀ t, t ≤ n → ∃ Q ∈ T t, Rel o.z (u t) (p t) Q ∧
      (A < x → ∀ i, pastD K o.z p a t i → (p t).d i < Q.d i) ∧
      (y < B → ∀ i, pastR p a t i → Strict o.z i (u t) ((p t).r i) (Q.r i)) := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨dx,dy,dz,rx,ry,rz⟩ := r.start
      obtain ⟨Dx,Dy,Dz,Rx,Ry,Rz⟩ := f
      refine ⟨q,m,⟨?_,?_,Rz.trans_le (l.trans (le_max_right _ _))⟩,?_,?_⟩
      · intro i
        rcases slots o i with h|h|h <;> rw [h] <;> linarith
      · intro i u
        rcases slots o i with h|h|h
        · rw [h]; linarith
        · rw [h]; linarith
        · exact (u h).elim
      · intro lt i u
        rcases slots o i with h|h|h
        · rw [h]; linarith
        · rw [h]; linarith
        · exact (u h).elim
      · intro lt i _
        rcases slots o i with h|h|h
        · left; rw [h]; linarith
        · left; rw [h]; linarith
        · exact .inr (.inr ⟨h,by rw [h,Rz]; exact l⟩)
    | succ t ih =>
      intro ht
      obtain ⟨Q,hQ,rel,sd,sr⟩ := ih (by omega)
      obtain ⟨R,k,g⟩ := r.next t ht Q hQ (pass_step rel (safe t ht) (r.run.pass t ht))
      have e := r.run.eq t ht
      refine ⟨R,k,?_,?_,?_⟩
      · rw [adv t ht]
        exact Replacement.step rel (safe t ht) e g (r.nonneg _ ht)
      · exact fun lt i h => JointStrict.dist rel e g (sd lt) i h
      · intro lt i h
        rw [adv t ht]
        exact demand rel (safe t ht) e g (sr lt) i h
  obtain ⟨Q,hQ,rel,d,s⟩ := stay n le_rfl
  have same := r.last.2 Q hQ (fun i => ⟨rel.dist i,by
    have g := all_slots rel i
    rwa [ex,max_eq_left (r.nonneg n le_rfl i)] at g⟩)
  subst Q
  constructor
  · exact ax.eq_or_lt.resolve_right fun l => (lt_irrefl _) (d l _ r.d)
  · refine yb.eq_or_lt.resolve_right fun l => ?_
    rcases s l _ r.r with g|g|⟨g,_⟩
    · exact lt_irrefl _ g
    · exact r.pos.not_ge g
    · exact o.yz g

theorem lemma_two (r : History n o K A B w H p a T) (S : ℕ → ℝ)
    (schedule : ∀ t, t < n → intact a t → S t = motion a o.z t) :
    ∃ h, Available a n w S h ∧ H ≤ h ∧ h ≤ w ∧
      OffsetCount.Best true {x | options o w h (T 0) x B} A ∧
      OffsetCount.Best false {y | options o w h (T 0) A y} B := by
  have nn : 0 ≤ H := (r.nonneg 0 (Nat.zero_le n) o.z).trans_eq r.run.init.2.2.2.1
  obtain ⟨h,key,lo,hi,u,u0,safe,adv,ex⟩ := threshold r.run S schedule nn
  have mem : options o w h (T 0) A B := ⟨_,r.mem,_,lo,r.start⟩
  refine ⟨h,key,lo,hi,⟨mem,?_⟩,⟨mem,?_⟩⟩
  · intro x y
    change options o w h (T 0) x B at y
    rw [← u0] at y
    change x ≤ A
    rcases le_total x A with a|a
    · exact a
    · exact (extremal r u safe adv ex y a le_rfl).1.ge
  · intro x y
    change options o w h (T 0) A x at y
    rw [← u0] at y
    change B ≤ x
    rcases le_total B x with a|a
    · exact a
    · exact (extremal r u safe adv ex y le_rfl a).2.ge

end Gilbert.JointExtremum
#print axioms Gilbert.JointExtremum.lemma_two
