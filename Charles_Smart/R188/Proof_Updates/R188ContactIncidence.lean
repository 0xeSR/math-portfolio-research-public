import Std
namespace R188ContactIncidence
open Lean.Grind
set_option maxHeartbeats 0

-- Crossed primitive edges have indices 0,...,n-1. For a fixed right
-- vertex p, convexity of its triangulation star gives an interval [l,r]
-- of edges incident to p. A B-face occurs exactly where the interval
-- enters/exits; endpoints 0 and n are the first/last triangles.
def incidentFace {A:Type} (R : Nat→A) (p:A) (n k:Nat) : Prop :=
 (k=0 ∧ 0<n ∧ R 0=p) ∨
 (k=n ∧ 0<n ∧ R (n-1)=p) ∨
 (0<k ∧ k<n ∧
 ((R (k-1)=p ∧ R k≠p) ∨ (R (k-1)≠p ∧ R k=p)))

theorem interval_faces {A:Type} (R:Nat→A) (p:A) (n l r:Nat)
 (hlr:l≤r)(hrn:r<n)
 (hinterval:∀i<n, R i=p ↔ l≤i∧i≤r) (k:Nat) :
 incidentFace R p n k ↔ k=l∨k=r+1:=by
 unfold incidentFace
 constructor
 · rintro (⟨hk,hn,he⟩|⟨hk,hn,he⟩|⟨hk0,hkn,hx⟩)
   · have hh: l≤0∧0≤r := (hinterval 0 hn).mp he
     omega
   · have hh: l≤n-1 ∧ n-1≤r := (hinterval (n-1) (by omega)).mp he
     omega
   · have hkprev:k-1<n:=by omega
     rcases hx with ⟨hprev,hcur⟩|⟨hprev,hcur⟩
     · have h1: l≤k-1 ∧ k-1≤r := (hinterval _ hkprev).mp hprev
       have h2: ¬(l≤k∧k≤r):=fun h=>hcur ((hinterval k hkn).mpr h)
       omega
     · have h1: l≤k ∧ k≤r := (hinterval _ hkn).mp hcur
       have h2: ¬(l≤k-1∧k-1≤r):=fun h=>hprev ((hinterval _ hkprev).mpr h)
       omega
 · intro hk
   rcases hk with hk|hk
   · subst k
     by_cases h0:l=0
     · left
       refine ⟨h0,by omega,?_⟩
       apply (hinterval 0 (by omega)).mpr
       omega
     · right;right
       refine ⟨by omega,by omega,Or.inr ⟨?_,?_⟩⟩
       · intro he
         have :=(hinterval (l-1) (by omega)).mp he
         omega
       · exact (hinterval l (by omega)).mpr (by omega)
   · subst k
     by_cases he:r+1=n
     · right;left
       refine ⟨he,by omega,?_⟩
       apply (hinterval (n-1) (by omega)).mpr
       omega
     · right;right
       refine ⟨by omega,by omega,Or.inl ⟨?_,?_⟩⟩
       · exact (hinterval r (by omega)).mpr (by omega)
       · intro hp
         have := (hinterval (r+1) (by omega)).mp hp
         omega

theorem exactly_two_distinct {A:Type} (R:Nat→A)(p:A)(n l r:Nat)
 (hlr:l≤r)(hrn:r<n)(hinterval:∀i<n,R i=p↔l≤i∧i≤r):
 ∃i j:Nat,i<j ∧ incidentFace R p n i ∧ incidentFace R p n j ∧
 ∀k,incidentFace R p n k→k=i∨k=j:=by
 refine ⟨l,r+1,by omega,?_,?_,?_⟩
 · exact (interval_faces R p n l r hlr hrn hinterval l).mpr (Or.inl rfl)
 · exact (interval_faces R p n l r hlr hrn hinterval (r+1)).mpr (Or.inr rfl)
 · intro k hk
   exact (interval_faces R p n l r hlr hrn hinterval k).mp hk

-- Abstract parity incidence at a physical lattice vertex. The boundary
-- of each crossed edge's contact chain is the pair of successive
-- triangle junctions. Summing an arbitrary length run telescopes.
def xorSum : Nat→(Nat→Bool)→Bool
| 0,_=>false
| n+1,f=>Bool.xor (xorSum n f) (f n)

theorem telescope (q:Nat→Bool)(l m:Nat):
 xorSum m (fun i=>Bool.xor (q (l+i)) (q (l+i+1))) =
 Bool.xor (q l) (q (l+m)):=by
 induction m with
 | zero=>simp[xorSum]
 | succ m ih=>
   simp only [xorSum,ih]
   have he:l+(m+1)=l+m+1:=by omega
   rw[he]
   cases h1:q l <;> cases h2:q (l+m) <;> cases h3:q (l+m+1) <;> decide

#print axioms interval_faces
#print axioms exactly_two_distinct
#print axioms telescope
end R188ContactIncidence
