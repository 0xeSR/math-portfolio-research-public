import Std
namespace SmartFinsler
open Lean.Grind
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
abbrev V (n:Nat) := Fin n → K
def sumV {n:Nat}(f:V (K:=K) n):K := match n with
 | 0=>0
 | _+1=>sumV (fun i=>f i.castSucc)+f (Fin.last _)
def dot {n:Nat}(p q:V (K:=K) n):K:=sumV (fun i=>p i*q i)
def zeroV {n:Nat}:V (K:=K) n:=fun _=>0
def lin {n:Nat}(a:K)(x y:V (K:=K) n):V (K:=K) n:=fun i=>a*x i+(1-a)*y i
def scale {n:Nat}(a:K)(x:V (K:=K) n):V (K:=K) n:=fun i=>a*x i
def sub {n:Nat}(x y:V (K:=K) n):V (K:=K) n:=fun i=>x i-y i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_zero (n:Nat):sumV (fun _:Fin n=>(0:K))=0:=by induction n with | zero=>rfl | succ n ih=>simp[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add {n:Nat}(f g:V (K:=K) n):sumV (fun i=>f i+g i)=sumV f+sumV g:=by
 induction n with
 | zero=>simp[sumV];grind
 | succ n ih=>simp only[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_scale {n:Nat}(a:K)(f:V (K:=K) n):sumV (fun i=>a*f i)=a*sumV f:=by
 induction n with
 | zero=>simp[sumV];grind
 | succ n ih=>simp only[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_sub {n:Nat}(q x y:V (K:=K) n):dot q (sub x y)=dot q x-dot q y:=by
 unfold dot sub
 have h:(fun i=>q i*(x i-y i))=(fun i=>q i*x i+(-1:K)*(q i*y i)):=by funext i;grind
 rw[h,sum_add,sum_scale];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_lin {n:Nat}(q x y:V (K:=K) n)(a:K):dot q (lin a x y)=a*dot q x+(1-a)*dot q y:=by
 unfold dot lin
 have h:(fun i=>q i*(a*x i+(1-a)*y i))=(fun i=>a*(q i*x i)+(1-a)*(q i*y i)):=by funext i;grind
 rw[h,sum_add,sum_scale,sum_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_scale {n:Nat}(q x:V (K:=K) n)(a:K):dot q (scale a x)=a*dot q x:=by
 unfold dot scale
 have h:(fun i=>q i*(a*x i))=(fun i=>a*(q i*x i)):=by funext i;grind
 rw[h,sum_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_zero {n:Nat}(q:V (K:=K) n):dot q zeroV=0:=by
 unfold dot zeroV
 have h:(fun i=>q i*0)=fun _=>0:=by funext i;grind
 rw[h,sum_zero]
def Subgrad {n:Nat}(H:V (K:=K) n→K)(p q:V (K:=K) n):Prop :=
 ∀x,H p+dot q (sub x p)≤H x
def support {n:Nat}(H:V (K:=K) n→K)(a q p:V (K:=K) n)(r:K):K :=
 dot q p+r*(1+H a-dot q a)
def Upper {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(p:V (K:=K) n)(r j:K):Prop :=
 δ*norm p r≤j ∧ ∀a q,ball a→Subgrad H a q→support H a q p r≤j
def FinslerLift {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(J:V (K:=K) n→K→K):Prop :=
 ∀p r,Upper H ball norm δ p r (J p r) ∧
   ∀j,Upper H ball norm δ p r j→J p r≤j
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem support_at_one {n:Nat}(H:V (K:=K) n→K)(a q p:V (K:=K) n):
 support H a q p 1=1+H a+dot q (sub p a):=by unfold support;rw[dot_sub];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem support_diagonal {n:Nat}(H:V (K:=K) n→K)(p q:V (K:=K) n):
 support H p q p 1=1+H p:=by unfold support;grind
theorem lift_at_one {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm δ J)(p:V (K:=K) n)(hp:ball p)
 (hn:δ*norm p 1≤1+H p)(hsg:∃q,Subgrad H p q):J p 1=1+H p:=by
 have hu:Upper H ball norm δ p 1 (1+H p):=by
   refine ⟨hn,?_⟩
   intro a q ha hq
   rw[support_at_one]
   have hh:=hq p
   grind
 obtain ⟨q,hq⟩:=hsg
 have hlow:1+H p≤J p 1:=by
   have hh:=(hJ p 1).1.2 p q hp hq
   rwa[support_diagonal] at hh
 have hhigh:=(hJ p 1).2 _ hu
 grind
def LiftedSubgrad {n:Nat}(J:V (K:=K) n→K→K)(p q:V (K:=K) n)(r h:K):Prop:=
 ∀x s,J p r+dot q (sub x p)+h*(s-r)≤J x s
theorem lift_subgradient {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm δ J)(p q:V (K:=K) n)(hp:ball p)
 (hn:δ*norm p 1≤1+H p)(hq:Subgrad H p q):
 LiftedSubgrad J p q 1 (1+H p-dot q p):=by
 intro x s
 rw[lift_at_one H ball norm δ J hJ p hp hn ⟨q,hq⟩,dot_sub]
 have hh:=(hJ x s).1.2 p q hp hq
 unfold support at hh
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem support_lin {n:Nat}(H:V (K:=K) n→K)(a q p p':V (K:=K) n)(r r' θ:K):
 support H a q (lin θ p p') (θ*r+(1-θ)*r')=
 θ*support H a q p r+(1-θ)*support H a q p' r':=by unfold support;rw[dot_lin];grind
theorem lift_convex {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm δ J)
 (hn:∀p p' r r' θ,0≤θ→θ≤1→δ*norm (lin θ p p') (θ*r+(1-θ)*r')≤θ*(δ*norm p r)+(1-θ)*(δ*norm p' r'))
 (p p':V (K:=K) n)(r r' θ:K)(hθ:0≤θ)(hθ':θ≤1):
 J (lin θ p p') (θ*r+(1-θ)*r')≤θ*J p r+(1-θ)*J p' r':=by
 apply (hJ _ _).2
 constructor
 · have h1:=(hJ p r).1.1
   have h2:=(hJ p' r').1.1
   have h3:=hn p p' r r' θ hθ hθ'
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left h1 hθ
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤1-θ by grind)
   grind
 · intro a q ha hq
   rw[support_lin]
   have h1:=(hJ p r).1.2 a q ha hq
   have h2:=(hJ p' r').1.2 a q ha hq
   have h4:=OrderedRing.mul_le_mul_of_nonneg_left h1 hθ
   have h5:=OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0≤1-θ by grind)
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem support_scale {n:Nat}(H:V (K:=K) n→K)(a q p:V (K:=K) n)(r θ:K):
 support H a q (scale θ p) (θ*r)=θ*support H a q p r:=by unfold support;rw[dot_scale];grind
theorem lift_pos {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm δ J)(p:V (K:=K) n)(r:K)(h:0<δ*norm p r):0<J p r:=by have hh:=(hJ p r).1.1;grind
theorem lift_homogeneous {n:Nat}(H:V (K:=K) n→K)(ball:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm δ J)
 (hn:∀p r θ,0≤θ→δ*norm (scale θ p) (θ*r)=θ*(δ*norm p r))
 (p:V (K:=K) n)(r θ:K)(hθ:0≤θ):
 J (scale θ p) (θ*r)=θ*J p r:=by
 have hhigh:J (scale θ p) (θ*r)≤θ*J p r:=by
   apply (hJ _ _).2
   refine ⟨?_,?_⟩
   · rw[hn p r θ hθ]
     exact OrderedRing.mul_le_mul_of_nonneg_left (hJ p r).1.1 hθ
   · intro a q ha hq
     rw[support_scale]
     exact OrderedRing.mul_le_mul_of_nonneg_left ((hJ p r).1.2 a q ha hq) hθ
 have hlow:θ*J p r≤J (scale θ p) (θ*r):=by
   by_cases hz:θ=0
   · subst θ
     have h1:=(hJ (scale 0 p) (0*r)).1.1
     rw[hn p r 0 (by grind)] at h1
     grind
   · have hp:0<θ:=by grind
     have h2:J p r≤J (scale θ p) (θ*r)*θ⁻¹:=by
       apply (hJ p r).2
       refine ⟨?_,?_⟩
       · have h3:=(hJ (scale θ p) (θ*r)).1.1
         rw[hn p r θ hθ] at h3
         apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hp).2
         grind
       · intro a q ha hq
         have h3:=(hJ (scale θ p) (θ*r)).1.2 a q ha hq
         rw[support_scale] at h3
         apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hp).2
         grind
     have hh:=(Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hp).1 h2
     grind
 grind
theorem lift_sublevel_slice {n:Nat}(H:V (K:=K) n→K)(ball openBall:V (K:=K) n→Prop)
 (norm:V (K:=K) n→K→K)(δ k:K)(J:V (K:=K) n→K→K)
 (hJ:FinslerLift H ball norm δ J)(hk:0≤k)(hz:H zeroV=0)
 (h0:ball zeroV)(hsub:∀p,H p≤k→openBall p)
 (hopen:∀p,openBall p→ball p)
 (hsg:∀p,ball p→∃q,Subgrad H p q)
 (hn:∀p,ball p→δ*norm p 1≤1+H p)
 (hcross:∀p,¬ball p→∃θ,0≤θ∧θ≤1∧ball (scale θ p)∧¬openBall (scale θ p))
 (hconv:∀p θ,0≤θ→θ≤1→J (scale θ p) 1≤θ*J p 1+(1-θ)*J zeroV 1)
 (p:V (K:=K) n):J p 1≤1+k↔H p≤k:=by
 constructor
 · intro hj
   by_cases hp:ball p
   · rw[lift_at_one H ball norm δ J hJ p hp (hn p hp) (hsg p hp)] at hj
     grind
   · obtain ⟨θ,hθ,hθ',hb,ho⟩:=hcross p hp
     have hcov:=hconv p θ hθ hθ'
     rw[lift_at_one H ball norm δ J hJ _ hb (hn _ hb) (hsg _ hb),
        lift_at_one H ball norm δ J hJ _ h0 (hn _ h0) (hsg _ h0),hz] at hcov
     have hh:=OrderedRing.mul_le_mul_of_nonneg_left hj hθ
     have hh2:=OrderedRing.mul_le_mul_of_nonneg_left hθ' hk
     have hx:H (scale θ p)≤k:=by grind
     exact False.elim (ho (hsub _ hx))
 · intro hh
   have hp:=hopen p (hsub p hh)
   rw[lift_at_one H ball norm δ J hJ p hp (hn p hp) (hsg p hp)]
   grind
end SmartFinsler
#print axioms SmartFinsler.sum_zero
#print axioms SmartFinsler.sum_add
#print axioms SmartFinsler.sum_scale
#print axioms SmartFinsler.dot_sub
#print axioms SmartFinsler.dot_lin
#print axioms SmartFinsler.dot_scale
#print axioms SmartFinsler.dot_zero
#print axioms SmartFinsler.support_at_one
#print axioms SmartFinsler.support_diagonal
#print axioms SmartFinsler.lift_at_one
#print axioms SmartFinsler.lift_subgradient
#print axioms SmartFinsler.support_lin
#print axioms SmartFinsler.lift_convex
#print axioms SmartFinsler.support_scale
#print axioms SmartFinsler.lift_pos
#print axioms SmartFinsler.lift_homogeneous
#print axioms SmartFinsler.lift_sublevel_slice
