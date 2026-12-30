import R199Support
set_option autoImplicit false
set_option maxHeartbeats 0
namespace R199Scalar
open GilbertCliqueCut R199Support
variable {I : Inst} {α : Type}

structure Scalar (α : Type) where
  nat : Nat → α
  add : α → α → α
  le : α → α → Prop
  cast_add : ∀ x y, add (nat x) (nat y) = nat (x+y)
  cast_le : ∀ x y, le (nat x) (nat y) ↔ x≤y
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x (nat 0) = x

inductive SWalk (A : Scalar α) (w : RE I → α) : RV I → RV I → α → Prop
| nil (u) : SWalk A w u u (A.nat 0)
| step {u v n} (e : RE I) : SWalk A w u (rsrc e) n → rvalid e → v=rdst e → SWalk A w u v (A.add n (w e))
| back {u v n} (e : RE I) : SWalk A w u (rdst e) n → rvalid e → v=rsrc e → SWalk A w u v (A.add n (w e))

def SConsistent (A : Scalar α) (w : RE I → α) : Prop :=
  ∀ e, rvalid e → ∀ n, SWalk A w (rsrc e) (rdst e) n → A.le (w e) n

def SRepair (A : Scalar α) (F : List (RE I)) (w : RE I → α) : Prop :=
  F.length ≤ I.K ∧ (∀ e, rvalid e → e ∉ F → w e=A.nat (wt e)) ∧ SConsistent A w

def SIORepair (A : Scalar α) (F : List (RE I)) (w : RE I → α) : Prop :=
  SRepair A F w ∧ ∀ e, rvalid e → A.le (A.nat (wt e)) (w e)

theorem scalar_walk_append (A : Scalar α) (w : RE I → α) {u v z : RV I} {n m : α}
    (h : SWalk A w u v n) (h' : SWalk A w v z m) :
    SWalk A w u z (A.add n m) := by
  induction h' with
  | nil => simpa [A.add_zero] using h
  | step e _ he hz ih =>
    have hh := SWalk.step e ih he hz
    simpa [A.add_assoc] using hh
  | back e _ he hz ih =>
    have hh := SWalk.back e ih he hz
    simpa [A.add_assoc] using hh

theorem scalar_lift_old (A : Scalar α) {F : List (RE I)} {w : RE I → α} (h : SRepair A F w)
    {u v : V I} {n : Nat} (p : Reach (oldFilter F) u v n) :
    SWalk A w (.old u) (.old v) (A.nat (2*n)) := by
  induction p with
  | nil => exact SWalk.nil _
  | step e _ hv hF he ih =>
    have hwt : w (.old e)=A.nat 2 := h.2.1 _ hv (fun hh => hF ((oldFilter_mem F e).mpr hh))
    have hh := SWalk.step (.old e) ih hv (congrArg RV.old he)
    rw [hwt,A.cast_add] at hh
    simpa [Nat.mul_add] using hh
  | back e _ hv hF he ih =>
    have hwt : w (.old e)=A.nat 2 := h.2.1 _ hv (fun hh => hF ((oldFilter_mem F e).mpr hh))
    have hh := SWalk.back (.old e) ih hv (congrArg RV.old he)
    rw [hwt,A.cast_add] at hh
    simpa [Nat.mul_add] using hh

theorem cut_of_scalar_repair (A : Scalar α) {F : List (RE I)} {w : RE I → α}
    (h : SRepair A F w) : Cut (oldFilter F) := by
  refine ⟨Nat.le_trans (oldFilter_len F) h.1,?_⟩
  intro n p
  obtain ⟨j,h1,h2,h3⟩ := one_intact h.1
  have h1' : w (.pend j false)=A.nat 2 := h.2.1 _ trivial h1
  have h2' : w (.pend j true)=A.nat 2 := h.2.1 _ trivial h2
  have h3' : w (.heavy j)=A.nat (2*I.ell+5) := h.2.1 _ trivial h3
  have hA : SWalk A w (.leaf j false) (.old (.main .S)) (A.nat 2) := by
    have hh := SWalk.step (A:=A) (w:=w) (.pend j false) (SWalk.nil (.leaf j false)) trivial rfl
    rw [h1',A.cast_add] at hh
    exact hh
  have hB := scalar_walk_append A w hA (scalar_lift_old A h p)
  rw [A.cast_add] at hB
  have hC : SWalk A w (.leaf j false) (.leaf j true) (A.nat (2+2*n+2)) := by
    have hh := SWalk.back (.pend j true) hB trivial rfl
    rwa [h2',A.cast_add] at hh
  have hD := h.2.2 (.heavy j) trivial _ hC
  rw [h3',A.cast_le] at hD
  omega

theorem scalar_cast_walk (A : Scalar α) (w : RE I → Nat) {u v : RV I} {n : α}
    (p : SWalk A (fun e => A.nat (w e)) u v n) :
    ∃ k, RWalk w u v k ∧ n=A.nat k := by
  induction p with
  | nil => exact ⟨0,RWalk.nil _,rfl⟩
  | step e _ hv he ih =>
    obtain ⟨k,hk,hn⟩ := ih
    exact ⟨k+w e,RWalk.step e hk hv he,by rw [hn,A.cast_add]⟩
  | back e _ hv he ih =>
    obtain ⟨k,hk,hn⟩ := ih
    exact ⟨k+w e,RWalk.back e hk hv he,by rw [hn,A.cast_add]⟩

theorem cast_integer_repair (A : Scalar α) {F : List (RE I)} {w : RE I → Nat}
    (h : Repair F w) : SRepair A F (fun e => A.nat (w e)) := by
  refine ⟨h.1,fun e hv hn => congrArg A.nat (h.2.1 e hv hn),?_⟩
  intro e he n p
  obtain ⟨k,hk,rfl⟩ := scalar_cast_walk A w p
  exact (A.cast_le _ _).mpr (h.2.2 e he k hk)

theorem cast_integer_io (A : Scalar α) {F : List (RE I)} {w : RE I → Nat}
    (h : IORepair F w) : SIORepair A F (fun e => A.nat (w e)) :=
  ⟨cast_integer_repair A h.1,fun e hv => (A.cast_le _ _).mpr (h.2 e hv)⟩

theorem clique_iff_scalar_repairs (A : Scalar α) (I : Inst) :
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → α), SRepair A F w) ∧
    (I.Clique ↔ ∃ (F : List (RE I)) (w : RE I → α), SIORepair A F w) := by
  constructor <;> constructor
  · intro h
    obtain ⟨F,w,hF⟩ := io_of_clique h
    exact ⟨F,fun e => A.nat (w e),cast_integer_repair A hF.1⟩
  · intro ⟨F,w,h⟩
    exact clique_of_cut (cut_of_scalar_repair A h)
  · intro h
    obtain ⟨F,w,hF⟩ := io_of_clique h
    exact ⟨F,fun e => A.nat (w e),cast_integer_io A hF⟩
  · intro ⟨F,w,h⟩
    exact clique_of_cut (cut_of_scalar_repair A h.1)

def intScalar : Scalar Int :=
  ⟨fun n => (n : Int),(·+·),(·≤·),by intros; omega,by intros; omega,by intros; omega,by intros; omega⟩

#print axioms scalar_walk_append
#print axioms scalar_lift_old
#print axioms cut_of_scalar_repair
#print axioms scalar_cast_walk
#print axioms cast_integer_repair
#print axioms cast_integer_io
#print axioms clique_iff_scalar_repairs
#print axioms intScalar
end R199Scalar

