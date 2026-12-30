import InradiusBinomial
namespace InradiusOneAxis
open Lean.Grind SandpileField SandpileGrid SandpileWalk SandpileMass SandpileOccupation SandpileSurvival InradiusBinomial
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
def Zchoose (t:Nat)(k:Int):K:=if 0≤k then B t k.toNat else 0
theorem Zchoose_step (t:Nat)(k:Int):Zchoose (K:=K) (t+1) k=Zchoose t (k-1)+Zchoose t k:=by
 unfold Zchoose
 by_cases hk:0≤k
 · by_cases h:k=0
   · subst k
     rw[if_pos (by omega),if_neg (by omega),if_pos (by omega)]
     change B (K:=K) (t+1) 0=0+B t 0
     rw[B_zero_right,B_zero_right];grind
   · have h1:0≤k-1:=by omega
     rw[if_pos hk,if_pos h1,if_pos hk,show k.toNat=(k-1).toNat+1 by omega,B_succ]
 · rw[if_neg hk,if_neg (by omega),if_neg hk];grind
def freeCount (t:Nat)(k:Int):K:=if ((t:Int)+k)%2=0 then Zchoose t (((t:Int)+k)/2) else 0
theorem free_step (t:Nat)(k:Int):freeCount (K:=K) (t+1) k=freeCount t (k-1)+freeCount t (k+1):=by
 unfold freeCount
 by_cases h:(((t+1:Nat):Int)+k)%2=0
 · have h1:((t:Int)+(k-1))%2=0:=by omega
   have h2:((t:Int)+(k+1))%2=0:=by omega
   rw[if_pos h,if_pos h1,if_pos h2,Zchoose_step]
   have e1:(((t+1:Nat):Int)+k)/2-1=((t:Int)+(k-1))/2:=by omega
   have e2:(((t+1:Nat):Int)+k)/2=((t:Int)+(k+1))/2:=by omega
   rw[e1,e2]
 · rw[if_neg h,if_neg (by omega),if_neg (by omega)];grind
theorem free_zero (k:Int):freeCount (K:=K) 0 k=if k=0 then 1 else 0:=by
 unfold freeCount
 by_cases hk:k=0
 · subst k
   change B (K:=K) 0 0=1
   exact B_zero_right 0
 · rw[if_neg hk]
   split
   next h=>
     unfold Zchoose
     split
     next h1=>
       have he:0<((((0:Nat):Int)+k)/2).toNat:=by omega
       exact B_support 0 _ he
     next=>rfl
   next=>rfl
theorem free_nonneg (t:Nat)(k:Int):0≤freeCount (K:=K) t k:=by
 unfold freeCount Zchoose
 split
 next=>split
       next=>exact B_nonneg _ _
       next=>grind
 next=>grind
theorem free_bound (t:Nat)(k:Int):freeCount (K:=K) t k≤B t ((t+1)/2):=by
 unfold freeCount Zchoose
 split
 next=>split
       next=>exact central_max _ _
       next=>exact B_nonneg _ _
 next=>exact B_nonneg _ _
noncomputable def delta (x:K):K:=by classical exact if x=0 then 1 else 0
noncomputable def raw (a:K):Nat→K→K
 |0=>delta
 |t+1=>fun x=>raw a t (x-a)+raw a t (x+a)
theorem raw_lattice (a:K)(ha:a≠0)(t:Nat)(k:Int):raw a t (z k*a)=freeCount t k:=by
 induction t generalizing k with
 | zero=>
   rw[raw,free_zero]
   by_cases h:k=0
   · subst k;rw[z_zero,if_pos rfl]
     unfold delta
     rw[if_pos (by grind)]
   · rw[if_neg h]
     unfold delta
     have hz:z (K:=K) k≠0:=by
       intro he
       by_cases hp:0<k
       · have h:=z_pos (K:=K) k hp;grind
       · have h:=z_pos (K:=K) (-k) (by omega)
         rw[z_neg,he] at h;grind
     rw[if_neg (by grind)]
 | succ t ih=>
   rw[raw,free_step]
   dsimp only
   have e1:z (K:=K) k*a-a=z (k-1)*a:=by rw[z_unshift];grind
   have e2:z (K:=K) k*a+a=z (k+1)*a:=by rw[z_shift];grind
   rw[e1,e2,ih,ih]
theorem raw_off (a:K)(t:Nat)(x:K)(h:∀k:Int,x≠z k*a):raw a t x=0:=by
 induction t generalizing x with
 | zero=>
   rw[raw]
   unfold delta
   have hn:x≠0:=by intro he;apply h 0;rw[z_zero,he];grind
   rw[if_neg hn]
 | succ t ih=>
   rw[raw]
   dsimp only
   have h1:∀k:Int,x-a≠z k*a:=by
     intro k hk
     apply h (k+1)
     rw[z_shift]
     grind
   have h2:∀k:Int,x+a≠z k*a:=by
     intro k hk
     apply h (k-1)
     rw[z_unshift]
     grind
   rw[ih _ h1,ih _ h2]
   grind
theorem raw_bound (a:K)(ha:a≠0)(t:Nat)(x:K):0≤raw a t x∧raw a t x≤B t ((t+1)/2):=by
 by_cases h:∃k:Int,x=z k*a
 · obtain ⟨k,rfl⟩:=h
   rw[raw_lattice a ha]
   exact ⟨free_nonneg _ _,free_bound _ _⟩
 · have he:raw a t x=0:=raw_off a t x (fun k hk=>h ⟨k,hk⟩)
   rw[he]
   exact ⟨by grind,B_nonneg _ _⟩
def Step (a:K)(f:K→K)(x:K):K:=(f (x-a)+f (x+a))*(2:K)⁻¹
noncomputable def iter (a:K):Nat→K→K
 |0=>delta
 |t+1=>Step a (iter a t)
theorem iter_raw (a:K)(t:Nat)(x:K):iter a t x=p2 t*raw a t x:=by
 induction t generalizing x with
 | zero=>rw[iter,raw];change delta x=1*delta x;grind
 | succ t ih=>
   rw[iter,raw]
   unfold Step
   dsimp only
   rw[ih,ih]
   change (p2 t*raw a t (x-a)+p2 t*raw a t (x+a))*(2:K)⁻¹=p2 t*2⁻¹*(raw a t (x-a)+raw a t (x+a))
   grind
theorem iter_bound (a:K)(ha:a≠0)(t:Nat)(x:K):0≤iter a t x∧iter a t x≤centralProb t:=by
 rw[iter_raw]
 have h:=raw_bound a ha t x
 have hp:=p2_pos (K:=K) t
 unfold centralProb
 exact ⟨OrderedRing.mul_nonneg (by grind) h.1,OrderedRing.mul_le_mul_of_nonneg_left h.2 (by grind)⟩
theorem step_bound (a:K)(f:K→K)(C:K)(h:∀x,0≤f x∧f x≤C):∀x,0≤Step a f x∧Step a f x≤C:=by
 intro x
 have h1:=h (x-a)
 have h2:=h (x+a)
 have hInv:=inv_pos (2:K) (by grind)
 have hCan:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 unfold Step
 have h3:=OrderedRing.mul_nonneg (show 0≤f (x-a)+f (x+a) by grind) (show 0≤(2:K)⁻¹ by grind)
 have h4:=OrderedRing.mul_le_mul_of_nonneg_right (show f (x-a)+f (x+a)≤2*C by grind) (show 0≤(2:K)⁻¹ by grind)
 grind
theorem step_comm (a b:K)(f:K→K):Step a (Step b f)=Step b (Step a f):=by
 funext x
 unfold Step
 rw[show x-a-b=x-b-a by grind,show x-a+b=x+b-a by grind,show x+a-b=x-b+a by grind,show x+a+b=x+b+a by grind]
 grind
#print axioms Zchoose_step
#print axioms free_step
#print axioms free_zero
#print axioms free_nonneg
#print axioms free_bound
#print axioms raw_lattice
#print axioms raw_off
#print axioms raw_bound
#print axioms iter_raw
#print axioms iter_bound
#print axioms step_bound
#print axioms step_comm
end InradiusOneAxis

