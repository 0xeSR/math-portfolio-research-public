import Std
namespace WalkAtoms
open Lean.Grind
def choose : Nat→Nat→Nat
 | 0,0=>1
 | 0,_+1=>0
 | _+1,0=>1
 | n+1,k+1=>choose n k+choose n (k+1)
theorem choose_zero (n:Nat):choose n 0=1:=by cases n <;> rfl
theorem choose_weight (n k:Nat):
 (k+1)*choose n (k+1)+k*choose n k=n*choose n k:=by
 induction n generalizing k with
 | zero=>cases k <;> simp[choose]
 | succ n ih=>
   cases k with
   | zero=>
     have h:=ih 0
     simp only[choose_zero, Nat.zero_add,Nat.one_mul,Nat.mul_one] at h
     simp[choose,choose_zero]
     omega
   | succ k=>
     have h1:=ih k
     have h2:=ih (k+1)
     simp only[choose]
     grind
theorem choose_lift (n k:Nat):(k+1)*choose (n+1) (k+1)=(n+1)*choose n k:=by
 have h:=choose_weight n k
 simp only[choose]
 grind
theorem monotone_before (n k:Nat)(h:2*k+1≤n):choose n k≤choose n (k+1):=by
 have hw:=choose_weight n k
 by_cases e:choose n k≤choose n (k+1)
 · exact e
 · have h':choose n (k+1)+1≤choose n k:=by omega
   have a:=Nat.mul_le_mul_left (k+1) h'
   have b:=Nat.mul_le_mul_right (choose n k) h
   grind
theorem monotone_after (n k:Nat)(h:n≤2*k+1):choose n (k+1)≤choose n k:=by
 have hw:=choose_weight n k
 by_cases e:choose n (k+1)≤choose n k
 · exact e
 · have h':choose n k+1≤choose n (k+1):=by omega
   have a:=Nat.mul_le_mul_left (k+1) h'
   have b:=Nat.mul_le_mul_right (choose n k) h
   grind
theorem choose_peak_left (n k d:Nat)(hk:k+d≤n/2):choose n k≤choose n (k+d):=by
 induction d with
 | zero=>simp
 | succ d ih=>
   have h:=ih (by omega)
   have h':=monotone_before n (k+d) (by omega)
   exact Nat.le_trans h h'
theorem choose_peak_right (n k d:Nat)(hk:n/2≤k):choose n (k+d)≤choose n k:=by
 induction d with
 | zero=>simp
 | succ d ih=>
   have h:=monotone_after n (k+d) (by omega)
   exact Nat.le_trans h ih
theorem choose_peak (n k:Nat):choose n k≤choose n (n/2):=by
 by_cases h:k≤n/2
 · have he:k+(n/2-k)=n/2:=by omega
   have hh:=choose_peak_left n k (n/2-k) (by omega)
   rwa[he] at hh
 · have he:n/2+(k-n/2)=k:=by omega
   have hh:=choose_peak_right n (n/2) (k-n/2) (by omega)
   rwa[he] at hh
def evenPeak (n:Nat):Nat:=choose (2*n) n
theorem central_odd_equal (n:Nat):choose (2*n+1) (n+1)=choose (2*n+1) n:=by
 have a:=monotone_before (2*n+1) n (by omega)
 have b:=monotone_after (2*n+1) n (by omega)
 omega
theorem even_step (n:Nat):(n+1)*evenPeak (n+1)=2*(2*n+1)*evenPeak n:=by
 have hl:=choose_lift (2*n) n
 rw[central_odd_equal] at hl
 have h2:=choose_lift (2*n+1) n
 unfold evenPeak
 have he:2*(n+1)=2*n+1+1:=by omega
 rw[he]
 grind
theorem odd_step (n:Nat):(n+1)*choose (2*n+1) n=(2*n+1)*evenPeak n:=by
 have hl:=choose_lift (2*n) n
 rw[central_odd_equal] at hl
 exact hl
theorem factor_bound (n:Nat):(n+2)*(2*n+1)^2≤4*(n+1)^3:=by
 have he:(n+2)*(2*n+1)^2+3*n+2=4*(n+1)^3:=by grind
 omega
theorem even_square (n:Nat):(n+1)*evenPeak n^2≤2^(4*n):=by
 induction n with
 | zero=>decide
 | succ n ih=>
   have hs:=even_step n
   have hEq:(n+1)^2*evenPeak (n+1)^2=4*(2*n+1)^2*evenPeak n^2:=by
     have h:=congrArg (fun k:Nat=>k*k) hs
     grind
   have h1:=Nat.mul_le_mul_right (4*evenPeak n^2) (factor_bound n)
   have h2:=Nat.mul_le_mul_left (16*(n+1)^2) ih
   have h3:(n+1)^2*((n+2)*evenPeak (n+1)^2)≤(n+1)^2*(16*2^(4*n)):=by
     calc
       _ = (n+2)*((n+1)^2*evenPeak (n+1)^2) := by grind
       _ = (n+2)* (4*(2*n+1)^2*evenPeak n^2) := by rw[hEq]
       _ = (n+2)*(2*n+1)^2*(4*evenPeak n^2) := by grind
       _ ≤ 4*(n+1)^3*(4*evenPeak n^2) := h1
       _ = 16*(n+1)^2*((n+1)*evenPeak n^2) := by grind
       _ ≤ 16*(n+1)^2*2^(4*n) := h2
       _ = (n+1)^2*(16*2^(4*n)) := by ac_rfl
   have h4:0<(n+1)^2:=Nat.pow_pos (by omega)
   have h5:=Nat.le_of_mul_le_mul_left h3 h4
   have he:4*(n+1)=4*n+4:=by omega
   rw[he,Nat.pow_add]
   simpa [Nat.mul_comm] using h5
theorem odd_le_twice (n:Nat):choose (2*n+1) n≤2*evenPeak n:=by
 have hs:=odd_step n
 have h1:=Nat.mul_le_mul_right (evenPeak n) (show 2*n+1≤2*(n+1) by omega)
 have h2:(n+1)*choose (2*n+1) n≤(n+1)*(2*evenPeak n):=by
   rw[hs]
   have he:(n+1)*(2*evenPeak n)=(2*(n+1))*evenPeak n:=by ac_rfl
   rwa[he]
 exact Nat.le_of_mul_le_mul_left h2 (by omega)
theorem atom_square (n k:Nat):(n+1)*choose n k^2≤2^(2*n+1):=by
 let m:=n/2
 have hm:n=2*m∨n=2*m+1:=by dsimp[m];omega
 have hP:=choose_peak n k
 have hM:n/2=m:=rfl
 rw[hM] at hP
 rcases hm with he|ho
 · have h1:choose n k≤evenPeak m:=by unfold evenPeak; rw[←he];exact hP
   have hs:choose n k^2≤evenPeak m^2:=by
     simpa [Nat.pow_succ] using Nat.mul_le_mul h1 h1
   have h2:=Nat.mul_le_mul_left (2*m+1) hs
   have h3:=Nat.mul_le_mul_right (evenPeak m^2) (show 2*m+1≤2*(m+1) by omega)
   have h4:=Nat.mul_le_mul_left 2 (even_square m)
   calc
     _ = (2*m+1)*choose n k^2:=by rw[he]
     _ ≤ (2*m+1)*evenPeak m^2:=h2
     _ ≤ 2*(m+1)*evenPeak m^2:=h3
     _ = 2*((m+1)*evenPeak m^2):=by ac_rfl
     _ ≤ 2*2^(4*m):=h4
     _ = 2^(2*n+1):=by
       have hz:2*n+1=4*m+1:=by omega
       rw[hz,Nat.pow_add];simp[Nat.mul_comm]
 · have h1:choose n k≤2*evenPeak m:=by
     have hp':choose n m≤2*evenPeak m:=by rw[ho];exact odd_le_twice m
     exact Nat.le_trans hP hp'
   have hs:choose n k^2≤(2*evenPeak m)^2:=by
     simpa [Nat.pow_succ] using Nat.mul_le_mul h1 h1
   have h2:=Nat.mul_le_mul_left (2*(m+1)) hs
   have h4:=Nat.mul_le_mul_left 8 (even_square m)
   calc
     _ = (2*(m+1))*choose n k^2:=by
       have hz:n+1=2*(m+1):=by omega
       exact congrArg (fun z:Nat=>z*choose n k^2) hz
     _ ≤ (2*(m+1))*(2*evenPeak m)^2:=h2
     _ = 8*((m+1)*evenPeak m^2):=by grind
     _ ≤ 8*2^(4*m):=h4
     _ = 2^(2*n+1):=by
       have hz:2*n+1=4*m+3:=by omega
       rw[hz,Nat.pow_add];simp[Nat.mul_comm]
end WalkAtoms
#print axioms WalkAtoms.atom_square
#print axioms WalkAtoms.choose_peak
#print axioms WalkAtoms.even_step
#print axioms WalkAtoms.even_square

