import Std
namespace SandpileGlue
open Lean.Grind
def row (h:Nat→Nat→Int)(j:Nat):Nat→Int
 | 0=>0
 | i+1=>row h j i+h i j
def col (v:Nat→Nat→Int)(i:Nat):Nat→Int
 | 0=>0
 | j+1=>col v i j+v i j
def potential (h v:Nat→Nat→Int)(i j:Nat):Int:=row h 0 i+col v i j
def CurlFree (h v:Nat→Nat→Int)(n:Nat):Prop:=
 ∀i j,i<n→j<n→h i j+v (i+1) j=v i j+h i (j+1)
theorem vertical (h v:Nat→Nat→Int)(i j:Nat):
 potential h v i (j+1)-potential h v i j=v i j:=by unfold potential;rw[col];omega
theorem horizontal (h v:Nat→Nat→Int)(n:Nat)(hc:CurlFree h v n)(i j:Nat)(hi:i<n)(hj:j≤n):
 potential h v (i+1) j-potential h v i j=h i j:=by
 induction j with
 | zero=>unfold potential;rw[col,col,row];omega
 | succ j ih=>
   have h1:=ih (by omega)
   have h2:=vertical h v (i+1) j
   have h3:=vertical h v i j
   have h4:=hc i j hi (by omega)
   omega
theorem gradient_unique (h v u w:Nat→Nat→Int)(n:Nat)
 (huH:∀i j,i<n→j≤n→u (i+1) j-u i j=h i j)
 (huV:∀i j,i≤n→j<n→u i (j+1)-u i j=v i j)
 (hwH:∀i j,i<n→j≤n→w (i+1) j-w i j=h i j)
 (hwV:∀i j,i≤n→j<n→w i (j+1)-w i j=v i j):
 ∀i j,i≤n→j≤n→u i j-w i j=u 0 0-w 0 0:=by
 intro i j hi hj
 have h0:∀i:Nat,i≤n→u i 0-w i 0=u 0 0-w 0 0:=by
   intro i;induction i with
   | zero=>intro _;rfl
   | succ i ih=>
     intro hi
     have h1:=ih (by omega)
     have h2:=huH i 0 (by omega) (by omega)
     have h3:=hwH i 0 (by omega) (by omega)
     omega
 induction j with
 | zero=>exact h0 i hi
 | succ j ih=>
   have h1:=ih (by omega)
   have h2:=huV i j hi (by omega)
   have h3:=hwV i j hi (by omega)
   omega
theorem zero_boundary (h v:Nat→Nat→Int)(n:Nat)(hc:CurlFree h v n)
 (hbottom:∀i,i<n→h i 0=0)(htop:∀i,i<n→h i n=0)
 (hleft:∀j,j<n→v 0 j=0)(hright:∀j,j<n→v n j=0):
 ∀i j,i≤n→j≤n→(i=0∨i=n∨j=0∨j=n)→potential h v i j=0:=by
 have hb:∀i:Nat,i≤n→potential h v i 0=0:=by
   intro i;induction i with
   | zero=>intro _;rfl
   | succ i ih=>
     intro hi
     have h1:=ih (by omega)
     have h2:=horizontal h v n hc i 0 (by omega) (by omega)
     have h3:=hbottom i (by omega)
     omega
 have hl:∀j:Nat,j≤n→potential h v 0 j=0:=by
   intro j;induction j with
   | zero=>intro _;rfl
   | succ j ih=>
     intro hj
     have h1:=ih (by omega)
     have h2:=vertical h v 0 j
     have h3:=hleft j (by omega)
     omega
 have hr:∀j:Nat,j≤n→potential h v n j=0:=by
   intro j;induction j with
   | zero=>intro _;exact hb n (by omega)
   | succ j ih=>
     intro hj
     have h1:=ih (by omega)
     have h2:=vertical h v n j
     have h3:=hright j (by omega)
     omega
 have ht:∀i:Nat,i≤n→potential h v i n=0:=by
   intro i;induction i with
   | zero=>intro _;exact hl n (by omega)
   | succ i ih=>
     intro hi
     have h1:=ih (by omega)
     have h2:=horizontal h v n hc i n (by omega) (by omega)
     have h3:=htop i (by omega)
     omega
 intro i j hi hj hbnd
 rcases hbnd with h|h|h|h
 · subst i;exact hl j hj
 · subst i;exact hr j hj
 · subst j;exact hb i hi
 · subst j;exact ht i hi
end SandpileGlue
#print axioms SandpileGlue.horizontal
#print axioms SandpileGlue.gradient_unique
#print axioms SandpileGlue.zero_boundary

