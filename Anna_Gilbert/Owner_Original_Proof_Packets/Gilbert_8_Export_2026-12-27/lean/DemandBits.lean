import BitOrder
import BitTape
import DemandThreshold
namespace Gilbert.DemandBits
open Gilbert.BitTape Gilbert.BitOrder Gilbert.DemandGraph Gilbert.DemandMatrix
open Gilbert.DemandDriver Gilbert.DemandCost Gilbert.MulticutTransfer
open SimpleGraph Real

def support {X : Type} [DecidableEq (Sym2 X)] (o : BitOrder.Order X) (ys : Bits) :=
  (ys.zip (o.vs ×ˢ o.vs) |>.filterMap fun z =>
    if z.1 then some s(z.2.1,z.2.2) else none).toFinset

def Accepts (M : Machine) (io : Bool) (C : ℝ) (q b d : ℕ) :=
  ∀ (X : Type) [Fintype X] [DecidableEq (Sym2 X)] (o : BitOrder.Order X)
    (G : SimpleGraph X) (w : Sym2 X → ℤ) (c : X → X → ℕ),
    (∀ x y, (c x y ≠ 0 ↔ G.Adj x y) ∧ (G.Adj x y → (c x y : ℤ) = w s(x,y))) →
    (∀ x y, G.Adj x y → ∀ p : G.Walk x y, Q5.wt w p < w s(x,y) →
      w s(x,y) - Q5.wt w p = 1) →
    let xs := pack (data 0 o.vs c)
    ∃ ys, Runs M xs ys (b * (xs.length+1)^d) ∧ ys.length = o.vs.length^2 ∧
      Supports G w io (support o ys) ∧
      ∀ T, Supports G w io T → ((support o ys).card:ℝ) ≤ C*(log (Fintype.card X))^q*T.card

variable (D : Data) [DecidableRel D.base.Adj]

local instance eqW : DecidableEq (W D) := fun x y =>
  decidable_of_iff (code D x = code D y) (code D).injective.eq_iff

def order : BitOrder.Order (W D) :=
  let g : Fin D.n ⊕ (Fin D.d × Fin (arcCount D+1)) → W D :=
    Sum.map id (copies D)
  fromCodes (fun x => some (g x)) (by
    rintro (x|⟨i,j⟩)
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr (i,⟨j.val,by rw [count_eq]; exact j.isLt⟩),rfl⟩)

def amount (x y : W D) := (cell D x y).toNat
def records := data 0 (order D).vs (amount D)
def project (ys : Bits) := extract D (support (order D) ys)

def limit (n : ℕ) := (((n+1)^5)^2+2)*((n+1)^5+1)

lemma costs (hn : 2 ≤ D.n) (uniq : Function.Injective (fun i => (D.s i,D.t i))) :
    (pack (records D)).length ≤ limit D.n ∧
    read (pack (records D)) 0 = records D ∧
    tick^[(pack (records D)).length] (records D,[]) = ([],(pack (records D)).reverse) := by
  have l : (order D).vs.length ≤ (D.n+1)^5 := by
    rw [BitOrder.length,Nat.card_eq_fintype_card]
    exact (MulticutTransfer.size D hn uniq).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have u (x y) : amount D x y ≤ (D.n+1)^5 := by
    apply le_trans _ (Nat.le_self_pow (by decide : 5 ≠ 0) (D.n+1))
    have h := (value D x y).2.2.2
    unfold amount; omega
  exact BitTape.matrix _ _ (Nat.zero_le _) l u

theorem transfer (hn : 2 ≤ D.n) (uniq : Function.Injective (fun i => (D.s i,D.t i)))
    {M : Machine} {io : Bool} {C : ℝ} {q b d : ℕ} (hc : 0 ≤ C)
    (ok : Accepts M io C q b d) :
    let xs := pack (records D)
    ∃ ys t, Runs M xs ys t ∧ xs.length+t ≤ limit D.n + b*(limit D.n+1)^d ∧
      Multicut D (project D ys) ∧
      ∀ F, Multicut D F → ((project D ys).card:ℝ) ≤ C*5^q*(log D.n)^q*F.card := by
  have eq (x y) : (amount D x y ≠ 0 ↔ (graph D).Adj x y) ∧
      ( (graph D).Adj x y → (amount D x y : ℤ) = weight D s(x,y)) := by
    obtain ⟨a,j,u,_⟩ := value D x y
    unfold amount
    exact ⟨by rw [← a]; omega,fun h => (Int.toNat_of_nonneg u).trans (j h)⟩
  obtain ⟨ys,r,_,v,w⟩ := ok _ (order D) (graph D) (weight D) (amount D)
    eq (fun _ _ _ p => unit_deficit D p)
  have f := (equivalence D io _).mp v
  obtain ⟨c,j⟩ := MulticutTransfer.transfer D hn uniq io _ f C hc q
    (fun T h => w _ ((equivalence D io _).mpr h))
  have l := (costs D hn uniq).1
  refine ⟨ys,_,r,Nat.add_le_add l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ l) _)),?_⟩
  unfold project
  rw [computed D f]
  exact ⟨c,j⟩

end Gilbert.DemandBits
#print axioms Gilbert.DemandBits.transfer
#print axioms Gilbert.DemandBits.costs
