import Std
namespace ThermalCircuit
set_option autoImplicit false
def parity {n:Nat}(w:List (Fin n))(j:Fin n):Bool:=List.count j w % 2 == 1
def toggle {n:Nat}(j:Fin (n+1))(x:Fin n→Bool):Fin n→Bool:=
 fun i=> x i ^^ ((j==i.castSucc) ^^ (j==Fin.last n))
def walk {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool):Fin n→Bool:=
 match w with
 | []=>x
 | j::r=>toggle j (walk r x)
theorem parity_cons {n:Nat}(j i:Fin n)(w:List (Fin n)):
 parity (j::w) i=((j==i) ^^ parity w i):=by
 unfold parity
 rw[List.count_cons]
 by_cases h:j=i
 · subst j
   rw[BEq.rfl]
   simp only [if_true, Bool.true_xor]
   cases hm:List.count i w%2
   · have hh:(List.count i w+1)%2=1:=by omega
     simp[hh]
   · rename_i k
     have hk:k=0:=by omega
     subst k
     have hh:(List.count i w+1)%2=0:=by omega
     simp[hh]
 · have hh:(j==i)=false:=by simp[h]
   simp[hh]
theorem walk_formula {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)(i:Fin n):
 walk w x i = (x i ^^ (parity w i.castSucc ^^ parity w (Fin.last n))):=by
 induction w with
 | nil=>simp[walk,parity]
 | cons j r ih=>
   rw[walk]
   unfold toggle
   rw[ih,parity_cons,parity_cons]
   cases x i <;> cases parity r i.castSucc <;> cases parity r (Fin.last n) <;>
      cases (j==i.castSucc) <;> cases (j==Fin.last n) <;> decide
theorem closed_iff {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool):
 walk w x=x ↔ ∀ i:Fin n,parity w i.castSucc=parity w (Fin.last n):=by
 constructor
 · intro h i
   have hw:=walk_formula w x i
   rw[h] at hw
   cases hx:x i <;> cases ha:parity w i.castSucc <;> cases hb:parity w (Fin.last n) <;> simp_all
 · intro h
   funext i
   rw[walk_formula,h i]
   simp
theorem all_odd_closed {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)
 (h:walk w x=x)(hs:parity w (Fin.last n)=true):
 ∀j:Fin (n+1),parity w j=true:=by
 intro j
 by_cases hj:j.val=n
 · have he:j=Fin.last n:=Fin.ext hj
   rw[he];exact hs
 · let i:Fin n:=⟨j.val,by omega⟩
   have he:i.castSucc=j:=Fin.ext rfl
   rw[←he,(closed_iff w x).mp h i,hs]
theorem odd_mem {n:Nat}(w:List (Fin n))(i:Fin n)(h:parity w i=true):i∈w:=by
 apply List.count_pos_iff.mp
 unfold parity at h
 have hm:List.count i w%2=1:=by simpa using h
 omega
theorem sign_changing_closed_length {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)
 (h:walk w x=x)(hs:parity w (Fin.last n)=true):n+1≤w.length:=by
 have H:=List.Nodup.length_le_of_subset (List.nodup_finRange (n+1))
   (show List.finRange (n+1) ⊆ w from fun j _=>odd_mem w j (all_odd_closed w x h hs j))
 simpa using H
theorem no_short_sign_change {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)
 (h:walk w x=x)(hl:w.length<n+1):parity w (Fin.last n)=false:=by
 cases hs:parity w (Fin.last n)
 · rfl
 · have hh:=sign_changing_closed_length w x h hs
   omega
theorem full_mem_length_nodup {n:Nat}(w:List (Fin n))(hlen:w.length=n)(hmem:∀j:Fin n,j∈w):w.Nodup:=by
 apply List.nodup_iff_count.mpr
 intro j
 by_cases hc:List.count j w≤1
 · exact hc
 · have hsub:List.finRange n⊆w.erase j:=by
     intro k _
     by_cases he:k=j
     · subst k
       apply List.count_pos_iff.mp
       rw[List.count_erase]
       simp
       omega
     · exact (List.mem_erase_of_ne he).mpr (hmem k)
   have hL:=List.Nodup.length_le_of_subset (List.nodup_finRange n) hsub
   rw[List.length_finRange,List.length_erase,if_pos (hmem j),hlen] at hL
   have hp:0<n:=by exact Nat.pos_of_ne_zero (by intro hn;subst n;exact Fin.elim0 j)
   omega
theorem minimal_sign_word_perm {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)
 (h:walk w x=x)(hs:parity w (Fin.last n)=true)(hl:w.length=n+1):
 w.Perm (List.finRange (n+1)):=by
 have hmem:∀j:Fin (n+1),j∈w:=fun j=>odd_mem w j (all_odd_closed w x h hs j)
 have hn:=full_mem_length_nodup w hl hmem
 apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange (n+1))).mpr
 intro j
 exact ⟨fun _=>List.mem_finRange j,fun _=>hmem j⟩
theorem parity_false_all_closed {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)
 (h:walk w x=x)(hs:parity w (Fin.last n)=false):
 ∀j:Fin (n+1),parity w j=false:=by
 intro j
 by_cases hj:j.val=n
 · have he:j=Fin.last n:=Fin.ext hj
   rw[he];exact hs
 · let i:Fin n:=⟨j.val,by omega⟩
   have he:i.castSucc=j:=Fin.ext rfl
   rw[←he,(closed_iff w x).mp h i,hs]
theorem nodup_proper_nonempty_not_closed {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)
 (hn:w.Nodup)(hp:0<w.length)(hl:w.length<n+1):walk w x≠x:=by
 intro h
 have hs:=no_short_sign_change w x h hl
 have ha:=parity_false_all_closed w x h hs
 cases w with
 | nil=>simp at hp
 | cons j r=>
   have hm:j∈j::r:=List.mem_cons_self
   have hc:=List.Nodup.count (a:=j) hn
   rw[if_pos hm] at hc
   have he:=ha j
   unfold parity at he
   rw[hc] at he
   contradiction
theorem strict_prefix_not_closed {n:Nat}(w:List (Fin (n+1)))(x:Fin n→Bool)
 (h:w.Perm (List.finRange (n+1)))(k:Nat)(hk:0<k)(hK:k<n+1):
 walk (w.take k) x≠x:=by
 have hn:=h.nodup_iff.mpr (List.nodup_finRange (n+1))
 have hlen:=h.length_eq
 rw[List.length_finRange] at hlen
 have ht:(w.take k).length=k:=by rw[List.length_take,hlen,Nat.min_eq_left (by omega)]
 exact nodup_proper_nonempty_not_closed _ _ (List.Nodup.sublist (List.take_sublist k w) hn)
   (by omega) (by omega)

end ThermalCircuit
#print axioms ThermalCircuit.walk_formula
#print axioms ThermalCircuit.closed_iff
#print axioms ThermalCircuit.sign_changing_closed_length
#print axioms ThermalCircuit.no_short_sign_change

#print axioms ThermalCircuit.minimal_sign_word_perm
#print axioms ThermalCircuit.strict_prefix_not_closed
