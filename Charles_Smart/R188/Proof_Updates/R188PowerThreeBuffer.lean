import Std
namespace R188PowerThreeBuffer
open Lean.Grind
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableRel ((·<·):K→K→Prop)]
local instance : NatCast K := Semiring.natCast

def mn (a b:K):K:=if a<b then a else b
def next (p:K×K):K×K:=if p.1<p.2 then (p.1,p.2-p.1) else (p.1-p.2,p.2)
def iter : Nat→K×K→K×K
|0,p=>p
|n+1,p=>next (iter n p)
def mu (p:K×K) (n:Nat):K:=mn (iter n p).1 (iter n p).2

theorem next_nonneg (p:K×K)(ha:0≤p.1)(hb:0≤p.2):
 0≤(next p).1 ∧ 0≤(next p).2:=by
 unfold next
 split <;> grind

theorem next_min (p:K×K) :
 mn (next p).1 (next p).2≤mn p.1 p.2:=by
 unfold next mn
 split <;> split <;> grind

theorem min_nonneg (a b:K)(ha:0≤a)(hb:0≤b):0≤mn a b:=by
 unfold mn;split <;> grind

theorem iter_nonneg (p:K×K)(ha:0≤p.1)(hb:0≤p.2)(n:Nat):
 0≤(iter n p).1 ∧ 0≤(iter n p).2:=by
 induction n with
 | zero=>exact ⟨ha,hb⟩
 | succ n ih=>exact next_nonneg _ ih.1 ih.2

theorem mu_bound (p:K×K)(n:Nat):mu p n≤(p.1+p.2)/2:=by
 induction n with
 | zero=>
   unfold mu iter mn
   split <;> grind
 | succ n ih=>
   have h:=next_min (iter n p)
   change mu p (n+1)≤mu p n at h
   grind

theorem mu_nonneg (p:K×K)(ha:0≤p.1)(hb:0≤p.2)(n:Nat):0≤mu p n:=by
 have h:=iter_nonneg p ha hb n
 exact min_nonneg _ _ h.1 h.2

-- Finite tail with weights 1/3,1/9,... . Its arbitrary-length bound
-- is half the uniform cap. The infinite real sum follows by a LUB.
def tail : Nat→(Nat→K)→K
|0,_=>0
|n+1,f=>(f 0+tail n (fun j=>f (j+1)))/3

theorem tail_bound (n:Nat)(f:Nat→K)(M:K)(hM:0≤M)(h:∀j,f j≤M):
 tail n f≤M/2:=by
 induction n generalizing f with
 | zero=>simp[tail];grind
 | succ n ih=>
   have hrest:=ih (fun j=>f (j+1)) (fun j=>h (j+1))
   have h0:=h 0
   simp only[tail]
   grind

theorem finite_error (p:K×K)(ha:0≤p.1)(hb:0≤p.2)(k n:Nat):
 tail n (fun j=>mu p (k+j))≤(p.1+p.2)/4:=by
 have hM:0≤(p.1+p.2)/2:=by grind
 have h:=tail_bound n (fun j=>mu p (k+j)) ((p.1+p.2)/2) hM (fun j=>mu_bound p (k+j))
 grind

theorem infinite_error (p:K×K)(ha:0≤p.1)(hb:0≤p.2)(k:Nat)(T:K)
 (hlub:∀b:K,(∀n,tail n (fun j=>mu p (k+j))≤b)→T≤b):
 T≤(p.1+p.2)/4:=hlub _ (fun n=>finite_error p ha hb k n)

-- Support inequality and translation of the cone epigraph.
theorem support_translate (α β x y Kfin Klimit:K)
 (he:Klimit-Kfin≤(α+β)/4)(h:Kfin≤α*x+β*y):
 Klimit≤α*(x+1/4)+β*(y+1/4):=by grind

-- Squared length of one-quarter lattice shift; |v_i+v_j|²≤2c.
theorem shift_squared (x y c:K)(h:x*x+y*y≤2*c):
 (x/4)*(x/4)+(y/4)*(y/4)≤c/8:=by grind

-- Buffer sum is exactly (3/4) sqrt(2c) when radius is half
-- sqrt(2c) and quarter-shift is one quarter sqrt(2c).
theorem buffer_add (r d s:K)(hr:r≤s/2)(hd:d≤s/4):
 r+d≤3*s/4:=by grind

#print axioms next_min
#print axioms finite_error
#print axioms infinite_error
#print axioms support_translate
#print axioms shift_squared
#print axioms buffer_add
end R188PowerThreeBuffer
