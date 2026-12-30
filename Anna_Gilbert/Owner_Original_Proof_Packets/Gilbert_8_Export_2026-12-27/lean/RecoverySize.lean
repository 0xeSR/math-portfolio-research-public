import RecoveryWork
import RepairOutput
/-! The executable backtracking routine works on unbounded rays. Bound
the magnitudes it actually chooses by an additive allowance per depth. -/
namespace Gilbert.RecoverySize
open Gilbert.RecoveryWork Gilbert.Rebuild Gilbert.TableBounds Gilbert.TreeSolver
open Gilbert.RepairOutput Gilbert.BacktrackPair Gilbert.IntegerDP Gilbert.IntegerBands
open Gilbert.TaggedNet Gilbert.OptimalBudget Finset

lemma size {i : Bin} {U : ℕ} (a : Gilbert.EndpointSize.Small U (band i)) :
    i.lo ≤ (U:ℤ) ∧ -(U:ℤ) ≤ i.hi := by
  have h : |(i.lo:ℝ)| ≤ U := a.1.2
  have k : |(i.hi:ℝ)| ≤ U := a.2.2
  exact ⟨by exact_mod_cast (abs_le.mp h).2,by exact_mod_cast (abs_le.mp k).1⟩

lemma lengths {i j : Bin} {U : ℕ} {z : ℤ} (p : 0 ≤ z)
    (a : Gilbert.EndpointSize.Small U (band i)) (b : Gilbert.EndpointSize.Small U (band j)) :
    (0 ≤ firstLen i j z ∧ firstLen i j z ≤ z+U) ∧
    (0 ≤ secondLen i j z ∧ secondLen i j z ≤ z+U) := by
  obtain ⟨a1,_⟩ := size a
  obtain ⟨b1,b2⟩ := size b
  have i0 := i.pos
  have j0 := j.pos
  unfold secondLen firstLen
  split <;> omega

variable {V : Type*} [DecidableEq V] {D : Finset (Sym2 V)} {w : Sym2 V → ℕ}
  {io : Bool} {M N B : ℕ} {p q : TaggedNet.Tree V}

def Bounded (D : Finset (Sym2 V)) (w : Sym2 V → ℕ) (io : Bool)
    (M N B : ℕ) (t : TaggedNet.Tree V) :=
  leaves t ≤ N → ∀ c < M, ∀ z : ℤ, 0 ≤ z → Contains (read (tab D w io M t) c) z →
    ∀ e, rebuild D w io M t c z e ≤ 1+z.toNat+leaves t*(N*B)

lemma step (s : Bool) (hw : ∀ e ∈ D, 1 ≤ w e) (hi : ∀ e ∈ D, w e ≤ B)
    (a : Bounded D w io M N B p) (b : Bounded D w io M N B q) :
    Bounded D w io M N B (node s p q) := by
  intro small c l z nz h e
  let P := tab D w io M p
  let Q := tab D w io M q
  have eq : tab D w io M (node s p q) = make (op s) M P Q := by cases s <;> rfl
  have le : leaves (node s p q) = leaves p + leaves q := by cases s <;> rfl
  rw [le] at small ⊢
  rw [eq] at h
  let v := select s P Q c z
  have k := children s P Q l (fun t u => (implements D w hw io M p t u).1)
    (fun t u => (implements D w hw io M q t u).1) h
  have low : v.1 ≤ c := k.1
  have lim : (0 ≤ v.2.1 ∧ v.2.1 ≤ z+↑(N*B)) ∧ (0 ≤ v.2.2 ∧ v.2.2 ≤ z+↑(N*B)) := by
    obtain ⟨r,d,m,g,j,_⟩ := found s P Q l z h
    have x := endpoints D w hi io M p _ (m.trans_lt l) _ g
    have y := endpoints D w hi io M q _ ((Nat.sub_le _ _).trans_lt l) _ j
    have L : Gilbert.EndpointSize.Small (N*B) (band r.a) :=
      ⟨Gilbert.EndpointSize.mono x.1 (Nat.mul_le_mul_right _ (by omega)),
       Gilbert.EndpointSize.mono x.2 (Nat.mul_le_mul_right _ (by omega))⟩
    have R : Gilbert.EndpointSize.Small (N*B) (band r.b) :=
      ⟨Gilbert.EndpointSize.mono y.1 (Nat.mul_le_mul_right _ (by omega)),
       Gilbert.EndpointSize.mono y.2 (Nat.mul_le_mul_right _ (by omega))⟩
    dsimp only [v,select]
    rw [d]
    cases s
    · simp [nz]; positivity
    · exact lengths nz L R
  have r := a (by omega) _ (low.trans_lt l) _ lim.1.1 k.2.1 e
  have t := b (by omega) (c-v.1) ((Nat.sub_le _ _).trans_lt l) v.2.2 lim.2.1 k.2.2.1 e
  have eq2 : rebuild D w io M (node s p q) c z e =
      mix p (rebuild D w io M p v.1 v.2.1) (rebuild D w io M q (c-v.1) v.2.2) e := by
    cases s <;> rfl
  have i := Nat.le_mul_of_pos_left (N*B) (positive p)
  have j := Nat.le_mul_of_pos_left (N*B) (positive q)
  rw [eq2,add_mul]
  unfold mix
  split <;> omega

theorem all (hw : ∀ e ∈ D, 1 ≤ w e) (hi : ∀ e ∈ D, w e ≤ B)
    (t : TaggedNet.Tree V) : Bounded D w io M N B t := by
  induction t with
  | tip x y =>
    intro _ c _ z _ _ e
    simp only [rebuild,floorLen]; omega
  | par p q l r => exact step false hw hi l r
  | ser p q l r => exact step true hw hi l r

end Gilbert.RecoverySize
#print axioms Gilbert.RecoverySize.all
