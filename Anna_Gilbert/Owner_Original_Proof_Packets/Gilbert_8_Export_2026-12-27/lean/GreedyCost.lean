import ExecutableBounds
/-! Loop budgets for the greedy compiler. Finite sets may be stored
as unsorted lists. Membership scans and pair formation are charged
at full length, even if the scan would stop early. -/
namespace Gilbert.GreedyCost
open Gilbert.GreedyWidth Gilbert.BagMinor Gilbert.TaggedNet Gilbert.RecoveryWork
open Finset

variable {V : Type*} [LinearOrder V]

lemma key_bound (p : TaggedNet.Tree V) : (keys p).card ≤ leaves p := by
  induction p with
  | tip => simp [leaves,keys]
  | par p q l r | ser p q l r => exact (card_union_le _ _).trans (Nat.add_le_add l r)

def traversal : TaggedNet.Tree V → ℕ
  | .tip _ _ => 1
  | .par p q | .ser p q => traversal p + traversal q + 1 + ((keys p).card + (keys q).card)^2

lemma traverse (p : TaggedNet.Tree V) {N : ℕ} (h : leaves p ≤ N) :
    traversal p + (1+N^2) ≤ (leaves p)* (2+N^2) := by
  induction p with
  | tip => simp [traversal,leaves]; omega
  | par p q l r | ser p q l r =>
    simp only [leaves] at h ⊢
    have a := l (by omega)
    have b := r (by omega)
    have c := Nat.pow_le_pow_left ((Nat.add_le_add (key_bound p) (key_bound q)).trans h) 2
    rw [traversal,add_mul]
    omega

/-- filter followed by finding a minimum, testing up to two nested
vertex loops and paying k for a key lookup and s for a subset scan. -/
def pickBudget (s k : ℕ) := (s*s+s)*(k+2*s+1)+4*s+1

/-- All degree filters, the neighbor set for the selected vertex,
two pair sets, the intersection and union. -/
def removeBudget (s a : ℕ) :=
  (s+2)*(s*(a+3)+1) + 2*((s*s+1)^2) + (a+s*s+1)^2 + (a+1)*(s*s+1) + 3*s+1

/-- A paired evaluation of the compiler and its loop budget. -/
def measured : ℕ → Finset V → Finset (Sym2 V) → Option (TaggedNet.Tree V × ℕ)
  | 0, S, _ => (pick S (fun a b => a ≠ b)).map fun p => (.tip p.1 p.2, pickBudget S.card 0)
  | n+1, S, A => do
    let z ← first (S.filter fun z => (nbr S A z).card ≤ 2)
    let (p,c) ← measured n (S.erase z) (suppress S A z)
    let K := keys p
    let N := nbr S A z
    let e ← pick (S.erase z) (fun a b => s(a,b) ∈ K ∧ N ⊆ {a,b})
    pure (grow s(e.1,e.2) z p, c + (removeBudget S.card A.card +
      pickBudget (S.erase z).card K.card + 2*traversal p))

def phase (N : ℕ) := removeBudget N N + pickBudget N N + 2*(N*(2+N^2))

theorem measured_ok (n : ℕ) (S : Finset V) (A : Finset (Sym2 V)) (w : Width S A)
    (size : S.card = n+2) :
    ∃ p c, measured n S A = some (p,c) ∧ compile n S A = some p ∧
      c ≤ (n+1) * phase (2*n+2) := by
  obtain ⟨p,u,v,ok,t,sub,k⟩ := compiled n S A w size
  have ha := (card_le_card sub).trans (key_bound p)
  rw [k] at ha
  clear t u v
  induction n generalizing S A p with
  | zero =>
    rw [compile] at ok
    obtain ⟨a,b,rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨_,pickBudget S.card 0,?_,by rw [compile,b]; rfl,?_⟩
    · rw [measured,b]; rfl
    · simp [phase,pickBudget,size,removeBudget]
  | succ n ih =>
    obtain ⟨z,m,l⟩ := low_vertex w (by omega)
    obtain ⟨x,hx,h⟩ := found (show (S.filter fun x => (nbr S A x).card ≤ 2).Nonempty from
      ⟨z,mem_filter.mpr ⟨m,l⟩⟩)
    obtain ⟨i,j⟩ := mem_filter.mp hx
    have sm : (S.erase x).card = n+2 := by rw [card_erase_of_mem i]; omega
    have ww := survives w x j
    obtain ⟨q,_,_,co,_,ss,kl⟩ := compiled n _ _ ww sm
    have ka := (card_le_card ss).trans (key_bound q)
    rw [kl] at ka
    obtain ⟨r,c,d,e,b⟩ := ih _ _ ww sm _ co ss kl ka
    rw [co] at e
    have eq := Option.some.inj e
    subst r
    let K := keys q
    let N := nbr S A x
    let t := pick (S.erase x) (fun a b => s(a,b) ∈ K ∧ N ⊆ {a,b})
    have z : (t.bind fun e => some (grow s(e.1,e.2) x q)) = some p := by
      simpa only [compile,h,co,Option.bind_some,Option.bind_eq_bind,pure] using ok
    cases y : t with
    | none => rw [y] at z; contradiction
    | some a =>
      rw [y] at z
      have eq : grow s(a.1,a.2) x q = p := Option.some.inj z
      let B := 2*(n+1)+2
      refine ⟨p,c+(removeBudget S.card A.card+pickBudget (S.erase x).card K.card+
        2*traversal q),?_,ok,?_⟩
      · rw [measured,h]
        change (measured n (S.erase x) (suppress S A x) >>= _) = _
        rw [d]
        change (t.bind fun e => some (grow s(e.1,e.2) x q,_)) = _
        rw [y]; simp [eq,K]
      · have bb : phase (2*n+2) ≤ phase B := by
          unfold phase removeBudget pickBudget
          gcongr <;> unfold B <;> omega
        have kk : K.card ≤ B := (key_bound q).trans (by unfold B; omega)
        have tt := traverse q (N:=B) (by unfold B; omega)
        have tq : traversal q ≤ B * (2+B^2) := by
          apply le_trans (Nat.le_add_right _ _)
          exact tt.trans (Nat.mul_le_mul_right _ (by unfold B; omega))
        rw [Nat.succ_mul (n+1) (phase B)]
        refine Nat.add_le_add (b.trans (Nat.mul_le_mul_left _ bb)) ?_
        change _ ≤ phase B
        unfold phase
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.mul_le_mul_left _ tq)
        · unfold removeBudget; gcongr <;> unfold B <;> omega
        · unfold pickBudget; gcongr <;> unfold B <;> omega

end Gilbert.GreedyCost
#print axioms Gilbert.GreedyCost.measured_ok
