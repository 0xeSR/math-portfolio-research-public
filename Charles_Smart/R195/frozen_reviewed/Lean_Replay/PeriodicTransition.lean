import PeelingSeries
namespace PeriodicTransition
open Lean.Grind PeelingGridArithmetic FiniteResetSpeed PeelingSeries
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_zero {n:Nat}:sum n (fun _:Fin n=>(0:K))=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[sum];rw[ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_at {n:Nat}(r:Fin n)(a:K):sum n (fun i=>if i=r then a else 0)=a:=by
 induction n with
 | zero=>exact Fin.elim0 r
 | succ n ih=>
   cases r using Fin.cases with
   | zero =>
     have E:(fun i:Fin n=>if i.succ=(0:Fin (n+1)) then a else 0)=(fun _=>0):=by
       funext i
       have h:i.succ ≠ (0:Fin (n+1)):=by
         intro h
         have H:=congrArg Fin.val h
         simp at H
       rw [if_neg h]
     simp only[sum,E,sum_zero]
     grind
   | succ r =>
     have E:(fun i:Fin n=>if i.succ=r.succ then a else 0)=(fun i=>if i=r then a else 0):=by
       funext i
       simp
     simp only[sum,E]
     have er:(0:Fin (n+1))≠r.succ:=by
       intro h
       have H:=congrArg Fin.val h
       simp at H
     rw[if_neg er,ih r]
     grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_split {n:Nat}(r:Fin n)(f:Fin n→K):sum n f=
  f r+sum n (fun i=>if i=r then 0 else f i):=by
 have E:f=(fun i=>(if i=r then f r else 0)+(if i=r then 0 else f i)):=by
   funext i;by_cases hi:i=r
   · rw[hi];simp;grind
   · simp[hi];grind
 -- Avoid recursive rewriting f inside itself.
 conv => lhs;rw[E]
 rw[sum_add,sum_at]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_swap {m n:Nat}(f:Fin m→Fin n→K):
    sum m (fun i=>sum n (f i))=sum n (fun j=>sum m (fun i=>f i j)):=by
 induction m with
 | zero=>simp only[sum];rw[sum_zero]
 | succ m ih=>
   simp only[sum]
   rw[ih]
   rw[sum_add]
structure MarkModel (K:Type)(m n:Nat)[Field K][LE K][LT K] where
 weights:Row K m
 update:Fin n→Fin m→Fin n
 resetMark:Fin m
 resetState:Fin n
 common:∀i,update i resetMark=resetState
 epsPos:0<weights.w resetMark
 epsCap:weights.w resetMark<1
def transition {m n:Nat}(W:MarkModel K m n)(i j:Fin n):K:=
 sum m (fun k=>if W.update i k=j then W.weights.w k else 0)
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem transition_mass {m n:Nat}(W:MarkModel K m n)(i:Fin n):sum n (transition W i)=1:=by
 unfold transition
 rw[sum_swap]
 have E:(fun k=>sum n (fun j=>if W.update i k=j then W.weights.w k else 0))=W.weights.w:=by
   funext k
   have F:(fun j=>if W.update i k=j then W.weights.w k else 0)=(fun j=>if j=W.update i k then W.weights.w k else 0):=by
     funext j
     by_cases h:j=W.update i k
     · rw[h]
     · have hh:W.update i k≠j:=fun q=>h q.symm
       simp[h,hh]
   rw[F,sum_at]
 rw[E,W.weights.one]
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem actual_action {m n:Nat}(W:MarkModel K m n)(i:Fin n)(x:Fin n→K):
    sum n (fun j=>transition W i j*x j)=sum m (fun k=>W.weights.w k*x (W.update i k)):=by
 have E:(fun j=>transition W i j*x j)=
    (fun j=>sum m (fun k=>x j*(if W.update i k=j then W.weights.w k else 0))) :=by
   funext j
   rw[sum_const_mul]
   unfold transition
   grind
 rw[E,sum_swap]
 have F:(fun k=>sum n (fun j=>x j*(if W.update i k=j then W.weights.w k else 0)))=
    (fun k=>W.weights.w k*x (W.update i k)):=by
   funext k
   have A:(fun j=>x j*(if W.update i k=j then W.weights.w k else 0))=
     (fun j=>if j=W.update i k then W.weights.w k*x (W.update i k) else 0):=by
       funext j
       by_cases h:j=W.update i k
       · rw[h];simp;grind
       · have hh:W.update i k≠j:=fun q=>h q.symm
         simp[h,hh];grind
   rw[A,sum_at]
 rw[F]
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem literal_common_reset {m n:Nat}(W:MarkModel K m n)(i:Fin n)(x:Fin n→K):
  sum n (fun j=>transition W i j*x j)=
    W.weights.w W.resetMark*x W.resetState+
    sum m (fun k=>if k=W.resetMark then 0 else W.weights.w k*x (W.update i k)):=by
 rw[actual_action]
 rw[sum_split W.resetMark]
 rw[W.common i]
theorem sum_nonneg {n:Nat}(f:Fin n→K)(h:∀i,0≤f i):0≤sum n f:=by
  have H:=sum_le (fun _=>0) f h
  rw[sum_zero] at H
  exact H
def residual {m n:Nat}(W:MarkModel K m n)(i j:Fin n):K:=
 transition W i j-(if j=W.resetState then W.weights.w W.resetMark else 0)
theorem residual_nonneg {m n:Nat}(W:MarkModel K m n)(i j:Fin n):0≤residual W i j:=by
 unfold residual transition
 rw[sum_split W.resetMark]
 have h:=W.common i
 rw[h]
 have E:(if W.resetState=j then W.weights.w W.resetMark else 0)=
        (if j=W.resetState then W.weights.w W.resetMark else 0):=by
    by_cases h:j=W.resetState
    · rw[h]
    · have H:W.resetState≠j:=fun q=>h q.symm
      simp[h,H]
 rw[E]
 have H:=sum_nonneg (fun k=>if k=W.resetMark then 0 else if W.update i k=j then W.weights.w k else 0)
  (by
    intro k
    by_cases H:k=W.resetMark
    · rw[if_pos H];grind
    · rw[if_neg H]
      by_cases J:W.update i k=j
      · rw[if_pos J]
        exact W.weights.nn k
      · rw[if_neg J];grind)
 grind
omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem residual_mass {m n:Nat}(W:MarkModel K m n)(i:Fin n):
  sum n (residual W i)=1-W.weights.w W.resetMark:=by
  unfold residual
  have E:(fun j=>transition W i j-(if j=W.resetState then W.weights.w W.resetMark else 0))=
    (fun j=>transition W i j+(-1)*(if j=W.resetState then W.weights.w W.resetMark else 0)):=by funext j;grind
  rw[E,sum_add,sum_const_mul,transition_mass,sum_at]
  grind
def makeChain {m n:Nat}(W:MarkModel K m n):ResetChain K n where
 reset:=W.resetState
 eps:=W.weights.w W.resetMark
 pos:=W.epsPos
 cap:=by have h:=W.epsCap;grind
 Q:=fun i=>{
  w:=fun j=>(1-W.weights.w W.resetMark)⁻¹*residual W i j
  nn:=by
    intro j
    have h:0<1-W.weights.w W.resetMark:=by have H:=W.epsCap;grind
    exact OrderedRing.mul_nonneg (show 0≤(1-W.weights.w W.resetMark)⁻¹ by have H:=Field.IsOrdered.inv_pos_iff.mpr h;grind) (residual_nonneg W i j)
  one:=by
    rw[sum_const_mul,residual_mass]
    have h:0<1-W.weights.w W.resetMark:=by have H:=W.epsCap;grind
    grind}
theorem actual_reset_chain {m n:Nat}(W:MarkModel K m n)(i:Fin n)(x:Fin n→K):
  act (makeChain W) x i=sum n (fun j=>transition W i j*x j):=by
  unfold act dot
  change W.weights.w W.resetMark*x W.resetState+(1-W.weights.w W.resetMark)*
     sum n (fun j=>(1-W.weights.w W.resetMark)⁻¹*residual W i j*x j)=_
  have hh:0<1-W.weights.w W.resetMark:=by have H:=W.epsCap;grind
  have E:(fun j=>(1-W.weights.w W.resetMark)⁻¹*residual W i j*x j)=
    (fun j=>(1-W.weights.w W.resetMark)⁻¹*(residual W i j*x j)):=by funext j;grind
  rw[E,sum_const_mul]
  have eq:(1-W.weights.w W.resetMark)*((1-W.weights.w W.resetMark)⁻¹*sum n (fun j=>residual W i j*x j))=
    sum n (fun j=>residual W i j*x j):=by grind
  rw[eq]
  have F:(fun j=>transition W i j*x j)=(fun j=>(if j=W.resetState then W.weights.w W.resetMark*x W.resetState else 0)+residual W i j*x j):=by
    funext j
    unfold residual
    by_cases H:j=W.resetState
    · rw[H];simp;grind
    · simp[H];grind
  rw[F,sum_add,sum_at]
end PeriodicTransition
#print axioms PeriodicTransition.transition_mass
#print axioms PeriodicTransition.actual_action
#print axioms PeriodicTransition.literal_common_reset
#print axioms PeriodicTransition.actual_reset_chain
