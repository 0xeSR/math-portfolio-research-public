import GilbertCachedRepair
namespace GilbertDPSize
open GilbertQ3 GilbertCachedDP GilbertDPBacktrack
def BoundedBin (B:Nat)(i:Bin):Prop:=i.lo≤B∧i.hi≤B
def BoundedRow (B:Nat)(L:List Bin):Prop:=∀i∈L,BoundedBin B i
theorem bounded_union (B:Nat)(i j:Bin)(hi:BoundedBin B i)(hj:BoundedBin B j):BoundedBin B (unionBin i j):=by
 dsimp[BoundedBin,unionBin] at *
 omega
theorem bounded_both (A B:Nat)(i j:Bin)(hi:BoundedBin A i)(hj:BoundedBin B j):BoundedBin (A+B) (both i j):=by
 dsimp[BoundedBin,both] at *
 split <;> (try split) <;> omega
theorem bounded_join (A B:Nat)(i j:Bin)(hi:BoundedBin A i)(hj:BoundedBin B j):BoundedBin (A+B) (joinBin i j):=by
 dsimp[BoundedBin,joinBin] at *
 split <;> split <;> omega
theorem bounded_leaf (io:Bool)(w c:Nat):BoundedBin w (leafBin io w c):=by
 dsimp[BoundedBin,leafBin]
 split <;> (try split) <;> (try split) <;> simp_all <;> omega
theorem bounded_put (B:Nat)(i:Bin)(L:List Bin)(hi:BoundedBin B i)(hL:BoundedRow B L):BoundedRow B (put i L):=by
 induction L generalizing i with
 |nil=>
   intro j hj
   have he:j=i:=by simpa[put] using hj
   exact he.symm▸hi
 |cons j L ih=>
   have hJ:=hL j (by simp)
   have hT:BoundedRow B L:=fun k hk=>hL k (by simp[hk])
   unfold put
   split
   · exact ih _ (bounded_union B i j hi hJ) hT
   · intro k hk
     rcases List.mem_cons.mp hk with rfl|hk
     · exact hJ
     · exact ih i hi hT k hk
theorem bounded_tidy (B:Nat)(L:List Bin)(hL:BoundedRow B L):BoundedRow B (tidy L):=by
 induction L with
 |nil=>intro j hj;contradiction
 |cons i L ih=>
   have hI:=hL i (by simp)
   have hT:=ih (fun j hj=>hL j (by simp[hj]))
   unfold tidy
   split
   · exact bounded_put B i _ hI hT
   · exact hT
theorem bounded_combine (ser:Bool)(A B:Nat)(L R:List Bin)(hL:BoundedRow A L)(hR:BoundedRow B R):BoundedRow (A+B) (combine ser L R):=by
 intro i hi
 unfold combine at hi
 obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hi
 obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
 cases ser
 · exact bounded_both A B a b (hL a ha) (hR b hb)
 · exact bounded_join A B a b (hL a ha) (hR b hb)
def weightSum : Plan→Nat
 |.leaf w=>w
 |.par p q=>weightSum p+weightSum q
 |.ser p q=>weightSum p+weightSum q
theorem bounded_table (io:Bool)(p:Plan)(C c:Nat)(hc:c≤C):BoundedRow (weightSum p) (GilbertQ3.read (table io p C) c):=by
 induction p generalizing c with
 |leaf w=>
   rw[row_leaf io w C c hc]
   intro i hi
   have he:i=leafBin io w c:=by simpa using hi
   rw[he]
   exact bounded_leaf io w c
 |par p q ih iq=>
   rw[row_par io p q C c hc]
   apply bounded_tidy
   intro i hi
   unfold raw at hi
   obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp hi
   have hA:a≤c:=by have H:=List.mem_range.mp ha;omega
   exact bounded_combine false (weightSum p) (weightSum q) _ _ (ih a (by omega)) (iq (c-a) (by omega)) i hm
 |ser p q ih iq=>
   rw[row_ser io p q C c hc]
   apply bounded_tidy
   intro i hi
   unfold raw at hi
   obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp hi
   have hA:a≤c:=by have H:=List.mem_range.mp ha;omega
   exact bounded_combine true (weightSum p) (weightSum q) _ _ (ih a (by omega)) (iq (c-a) (by omega)) i hm
theorem bounded_cached (io:Bool)(p:Plan)(C c:Nat)(hc:c≤C):BoundedRow (weightSum p) (GilbertQ3.read (rows (cache io C p)) c):=by rw[cache_rows];exact bounded_table io p C c hc
def AllWeightsLe (M:Nat):Plan→Prop
 |.leaf w=>w≤M
 |.par p q=>AllWeightsLe M p∧AllWeightsLe M q
 |.ser p q=>AllWeightsLe M p∧AllWeightsLe M q
theorem weightSum_le (M:Nat)(p:Plan)(h:AllWeightsLe M p):weightSum p≤GilbertIntervalConnection.leaves p*M:=by
 induction p with
 |leaf w=>simpa[weightSum,GilbertIntervalConnection.leaves] using (show w≤M from h)
 |par p q ih iq|ser p q ih iq=>
   change weightSum p+weightSum q≤(GilbertIntervalConnection.leaves p+GilbertIntervalConnection.leaves q)*M
   rw[Nat.add_mul]
   exact Nat.add_le_add (ih h.1) (iq h.2)
theorem nat_le_pow_two (n:Nat):n≤2^n:=by
 induction n with
 |zero=>decide
 |succ n ih=>
   rw[Nat.pow_succ]
   have h:0<2^n:=Nat.pow_pos (by decide)
   omega
theorem numerical_bit_bound (B:Nat)(p:Plan)(h:AllWeightsLe (2^B) p)(io:Bool)(C c:Nat)(hc:c≤C):
 ∀i∈GilbertQ3.read (rows (cache io C p)) c,i.lo≤2^(B+GilbertIntervalConnection.leaves p)∧i.hi≤2^(B+GilbertIntervalConnection.leaves p):=by
 intro i hi
 have H:=bounded_cached io p C c hc i hi
 have hW:=weightSum_le (2^B) p h
 have hN:=Nat.mul_le_mul_right (2^B) (nat_le_pow_two (GilbertIntervalConnection.leaves p))
 rw[←Nat.pow_add] at hN
 have hL:weightSum p≤2^(B+GilbertIntervalConnection.leaves p):=by rw[Nat.add_comm];exact Nat.le_trans hW hN
 exact ⟨Nat.le_trans H.1 hL,Nat.le_trans H.2 hL⟩

theorem splitPoint_bound (M:Nat)(i j:Bin)(t:Nat)(hi:i.lo≤M)(hj:j.lo≤M)(ht:t≤M):
 (splitPoint i j t).1≤M∧(splitPoint i j t).2≤M:=by
 unfold splitPoint
 dsimp
 omega
end GilbertDPSize
#print axioms GilbertDPSize.numerical_bit_bound
#print axioms GilbertDPSize.splitPoint_bound
