import Std
namespace R188PatchCone
open Lean.Grind
set_option maxHeartbeats 0
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
abbrev V(K:Type):=K×K

def det (u v:V K):K:=u.1*v.2-u.2*v.1
def dot (u v:V K):K:=u.1*v.1+u.2*v.2
def add (u v:V K):V K:=(u.1+v.1,u.2+v.2)
def sub (u v:V K):V K:=(u.1-v.1,u.2-v.2)
def mul (a:K)(v:V K):V K:=(a*v.1,a*v.2)
def J (v:V K):V K:=(-v.2,v.1)

-- The directions of adjacent sides at the apex are -J u and J v;
-- their outward normals u,v bound the exact normal cone.
theorem cone_coordinates (u v t:V K)
 (hd:0<det u v)(h1:dot t (J u)≥0)(h2:dot t (J v)≤0):
 ∃a b:K,0≤a ∧ 0≤b ∧ t=add (mul a u) (mul b v):=by
 let D:=det u v
 let a:=det t v / D
 let b:=det u t / D
 have hD:0<D:=hd
 have e1:a*D=det t v:=by dsimp[a,D];grind
 have e2:b*D=det u t:=by dsimp[b,D];grind
 have he1:0≤det t v:=by unfold dot J at h2;unfold det;grind
 have he2:0≤det u t:=by unfold dot J at h1;unfold det;grind
 have ha:0≤a:=by
   by_cases h:0≤a
   · exact h
   · have hm:=OrderedRing.mul_pos (show 0< -a by grind) hD
     grind
 have hb:0≤b:=by
   by_cases h:0≤b
   · exact h
   · have hm:=OrderedRing.mul_pos (show 0< -b by grind) hD
     grind
 refine ⟨a,b,ha,hb,?_⟩
 apply Prod.ext
 · change t.1=a*u.1+b*v.1
   have eq:D*(t.1-(a*u.1+b*v.1))=0:=by
     have et1:=congrArg (fun x:K=>u.1*x) e1
     have et2:=congrArg (fun x:K=>v.1*x) e2
     dsimp [D,det] at *
     grind
   grind
 · change t.2=a*u.2+b*v.2
   have eq:D*(t.2-(a*u.2+b*v.2))=0:=by
     have et1:=congrArg (fun x:K=>u.2*x) e1
     have et2:=congrArg (fun x:K=>v.2*x) e2
     dsimp [D,det] at *
     grind
   grind

theorem sq_nonneg (x:K):0≤x*x:=by
 by_cases h:0≤x
 · exact OrderedRing.mul_nonneg h h
 · have h0:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind)
   grind

theorem sq_zero (x:K)(h:x*x=0):x=0:=by grind

-- Projection variational inequality entails squared distance comparison.
theorem projection_compare (x p q:V K)
 (h:dot (sub x p) (sub q p)≤0):
 dot (sub x p) (sub x p)≤dot (sub x q) (sub x q):=by
 have h1:=sq_nonneg (q.1-p.1)
 have h2:=sq_nonneg (q.2-p.2)
 unfold dot sub at *
 grind

-- Two candidate nearest points with the variational inequality are equal.
theorem projection_unique (x p q:V K)
 (hp:dot (sub x p) (sub q p)≤0)(hq:dot (sub x q) (sub p q)≤0):
 p=q:=by
 have h1:=sq_nonneg (q.1-p.1)
 have h2:=sq_nonneg (q.2-p.2)
 unfold dot sub at hp hq
 have z1:(q.1-p.1)*(q.1-p.1)=0:=by grind
 have z2:(q.2-p.2)*(q.2-p.2)=0:=by grind
 apply Prod.ext
 · have :=sq_zero _ z1;grind
 · have :=sq_zero _ z2;grind

#print axioms cone_coordinates
#print axioms projection_compare
#print axioms projection_unique
end R188PatchCone
