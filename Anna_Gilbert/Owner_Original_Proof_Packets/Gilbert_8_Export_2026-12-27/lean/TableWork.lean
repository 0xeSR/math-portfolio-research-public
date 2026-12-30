import Network

/-! Pair attempts and stored rows, given the input and output tables from
the network dynamic program. All child pairs are counted before filtering. -/
namespace Gilbert.TableWork
open Gilbert.IntervalCharge Gilbert.Network Finset

/-- s leaves, root table F, total records r, candidate pairs w. -/
inductive Count (M : ℕ) : ℕ → Finset Row → ℕ → ℕ → Prop where
  | leaf {f F} (b : Built M 1 f F) : Count M 1 F F.card 0
  | merge {s t F G H h r u w v} (left : Count M s F r w) (right : Count M t G u v)
      (b : Built M (s+t) h H) :
      Count M (s+t) H (r+u+H.card) (w+v+F.card*G.card)

theorem totals {M n F r w} (c : Count M n F r w) :
    1 ≤ n ∧ F.card ≤ n*M ∧ r ≤ n^2*M ∧ 2*w+n*M^2 ≤ n^2*M^2 := by
  induction c with
  | leaf b =>
    have h := (table_bound b).2
    exact ⟨le_rfl,h,by simpa using h,by simp⟩
  | @merge s t F G H h r u w v left right b il ir =>
    obtain ⟨s1,fs,rs,ws⟩ := il
    obtain ⟨t1,gt,ut,vt⟩ := ir
    have hn := (table_bound b).2
    have st : s+t ≤ 2*s*t := by nlinarith
    refine ⟨by omega,hn,?_,?_⟩
    · calc
        _ ≤ s^2*M+t^2*M+(s+t)*M := Nat.add_le_add (Nat.add_le_add rs ut) hn
        _ ≤ s^2*M+t^2*M+(2*s*t)*M := Nat.add_le_add le_rfl (Nat.mul_le_mul_right M st)
        _ = _ := by ring
    · have cross := Nat.mul_le_mul fs gt
      nlinarith only [ws,vt,cross]

theorem pair_attempts {M n F r w} (c : Count M n F r w) :
    2*w ≤ n*(n-1)*M^2 := by
  obtain ⟨p,_,_,t⟩ := totals c
  have h : n = n-1+1 := by omega
  have e : n^2*M^2 = n*(n-1)*M^2+n*M^2 := by
    calc
      _ = n*(n-1+1)*M^2 := by rw [← h]; ring
      _ = _ := by ring
  omega

end Gilbert.TableWork
#print axioms Gilbert.TableWork.totals
#print axioms Gilbert.TableWork.pair_attempts
