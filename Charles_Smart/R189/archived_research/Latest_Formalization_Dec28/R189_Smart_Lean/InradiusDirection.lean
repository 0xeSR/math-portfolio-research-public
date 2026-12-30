import WilliamsPolynomial
import SandpileGrid
import KenyonRealRootStability
namespace InradiusDirection
open Lean.Grind SandpileGrid SandpileField WilliamsPolynomial DictionaryFinite SmartMatrixLimit SmartRealCompactness SmartSupConvolution
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
theorem all_coeff_zero (cs:List K)(hz:∀x:K,evalU x cs=0):∀c∈cs,c=0:=by
 induction cs with
 | nil=>intro c h;exact False.elim (List.not_mem_nil h)
 | cons c cs ih=>
   have h0:=hz 0
   change c+0*evalU (0:K) cs=0 at h0
   have hc:c=0:=by grind
   have hTail:∀x:K,(1:K)<x→x<2→evalU x cs=0:=by
     intro x hx h2
     have h:=hz x
     change c+x*evalU x cs=0 at h
     rw[hc] at h
     have hn:x≠0:=by grind
     grind
   have hAll:=zero_interval cs 1 2 (by grind) hTail
   intro q hq
   rcases List.mem_cons.mp hq with h|h
   · exact h.trans hc
   · exact ih hAll q h
theorem z_eq_zero (q:Int)(h:z (K:=K) q=0):q=0:=by
 by_cases hq:q=0
 · exact hq
 · by_cases hp:0<q
   · have h1:=z_pos (K:=K) q hp;grind
   · have h1:=z_pos (K:=K) (-q) (by omega)
     rw[z_neg,h] at h1
     grind
theorem sumF_head {m:Nat}(f:Fin (m+1)→K):
 sumF (m+1) f=f 0+sumF m (fun i=>f i.succ):=by
 induction m with
 | zero=>rw[sumF_succ,sumF_zero,sumF_zero];change (0:K)+f 0=f 0+0;grind
 | succ m ih=>
   rw[sumF_succ,ih]
   have he1:(fun i:Fin m=>f i.succ.castSucc)=(fun i=>f i.castSucc.succ):=by
     funext i;rw[Fin.succ_castSucc]
   have he2:(Fin.last m).succ=Fin.last (m+1):=Fin.succ_last m
   rw[sumF_succ,he1,he2]
   change f 0+sumF m (fun i=>f i.castSucc.succ)+f (Fin.last (m+1))=
     f 0+(sumF m (fun i=>f i.castSucc.succ)+f (Fin.last (m+1)))
   grind
def curve (t:K)(d:Nat)(i:Fin d):K:=t^i.val
def intDot {d:Nat}(v:Vec (K:=K) d)(q:Fin d→Int):K:=sumF d (fun i=>v i*z (q i))
def coeffs {d:Nat}(q:Fin d→Int):List K:=List.ofFn (fun i=>z (q i))
theorem intDot_curve {d:Nat}(t:K)(q:Fin d→Int):intDot (curve t d) q=evalU t (coeffs (K:=K) q):=by
 induction d with
 | zero=>unfold intDot coeffs;rw[sumF_zero,List.ofFn_zero,evalU]
 | succ d ih=>
   unfold intDot
   rw[sumF_head]
   unfold coeffs
   rw[List.ofFn_succ,evalU]
   have he:(fun i:Fin d=>curve t (d+1) i.succ*z (q i.succ))=(fun i=>t*(curve t d i*z (q i.succ))):=by
     funext i
     unfold curve
     change t^(i.val+1)*z (q i.succ)=t*(t^i.val*z (q i.succ))
     rw[Semiring.pow_succ];grind
   rw[he,sumF_scale]
   have h:=ih (fun i=>q i.succ)
   change sumF d (fun i=>curve t d i*z (q i.succ))=evalU t (List.ofFn (fun i=>z (q i.succ))) at h
   rw[h]
   have h0:curve t (d+1) 0=1:=by unfold curve;change t^0=1;rw[Semiring.pow_zero]
   rw[h0];grind
theorem coeffs_nonzero {d:Nat}(q:Fin d→Int)(hq:q≠(fun _=>0))(lo hi:K)(h:lo<hi):
 ∃t:K,lo<t∧t<hi∧evalU t (coeffs (K:=K) q)≠0:=by
 by_cases he:∃t:K,lo<t∧t<hi∧evalU t (coeffs (K:=K) q)≠0
 · exact he
 · apply False.elim
   apply hq
   have hZ:∀x:K,lo<x→x<hi→evalU x (coeffs (K:=K) q)=0:=by
     intro x hx hy
     by_cases h0:evalU x (coeffs (K:=K) q)=0
     · exact h0
     · exact False.elim (he ⟨x,hx,hy,h0⟩)
   have hAll:=zero_interval (coeffs (K:=K) q) lo hi h hZ
   have hC:=all_coeff_zero (coeffs (K:=K) q) hAll
   funext i
   apply z_eq_zero (K:=K)
   apply hC
   unfold coeffs
   exact List.mem_ofFn.mpr ⟨i,rfl⟩
theorem eval_cont (cs:List K):KenyonRealRootStability.ScalarCont (fun t=>evalU t cs):=by
 intro xs x hx
 induction cs with
 | nil=>exact conv_const 0
 | cons c cs ih=>exact conv_add _ _ _ _ (conv_const c) (conv_mul _ _ _ _ hx ih)
def intList (N:Nat):List Int:=List.ofFn (fun i:Fin (2*N+1)=>(i.val:Int)-(N:Int))
theorem intList_mem (N:Nat)(q:Int)(hL:-(N:Int)≤q)(hU:q≤(N:Int)):q∈intList N:=by
 let k:Nat:=(q+(N:Int)).toNat
 have hk:k<2*N+1:=by dsimp[k];omega
 unfold intList
 apply List.mem_ofFn.mpr
 exact ⟨⟨k,hk⟩,by dsimp[k];omega⟩
def vectors (d N:Nat):List (Fin d→Int):=
 match d with
 |0=>[fun i=>Fin.elim0 i]
 |d+1=>(intList N).flatMap (fun a=>(vectors d N).map (fun q=>Fin.cases a q))
theorem vectors_mem (d N:Nat)(q:Fin d→Int)(h:∀i,-(N:Int)≤q i∧q i≤(N:Int)):
 q∈vectors d N:=by
 induction d with
 | zero=>
   unfold vectors
   have he:q=(fun i=>Fin.elim0 i):=by funext i;exact Fin.elim0 i
   rw[he];exact List.mem_cons.mpr (Or.inl rfl)
 | succ d ih=>
   unfold vectors
   apply List.mem_flatMap.mpr
   refine ⟨q 0,intList_mem N (q 0) (h 0).1 (h 0).2,?_⟩
   apply List.mem_map.mpr
   refine ⟨fun i=>q i.succ,ih _ (fun i=>h i.succ),?_⟩
   funext i
   refine Fin.cases (motive:=fun i=>Fin.cases (q 0) (fun i=>q i.succ) i=q i) ?_ ?_ i
   · rfl
   · intro i;rfl
theorem bounded_vector (d:Nat)(q:Fin d→Int):∃N:Nat,∀i,-(N:Int)≤q i∧q i≤(N:Int):=by
 induction d with
 | zero=>exact ⟨0,fun i=>Fin.elim0 i⟩
 | succ d ih=>
   obtain ⟨N,hN⟩:=ih (fun i=>q i.succ)
   refine ⟨N+(q 0).natAbs,?_⟩
   intro i
   refine Fin.cases (motive:=fun i=>-((N+(q 0).natAbs:Nat):Int)≤q i∧q i≤((N+(q 0).natAbs:Nat):Int)) ?_ ?_ i
   · have h:=Int.natAbs_eq (q 0);omega
   · intro i;have h:=hN i;omega
def cap (a b:K):K:=if a≤b then a else b
theorem cap_props (a b:K)(ha:0<a)(hb:0<b):0<cap a b∧cap a b≤a∧cap a b≤b:=by unfold cap;split <;> grind
theorem avoid_one {d:Nat}(sup:SupExists (K:=K))(q:Fin d→Int)(hq:q≠(fun _=>0))(lo hi:K)(h:lo<hi):
 ∃l u:K,lo<l∧l<u∧u<hi∧∀t,l≤t→t≤u→evalU t (coeffs (K:=K) q)≠0:=by
 obtain ⟨t,ht1,ht2,ht⟩:=coeffs_nonzero q hq lo hi h
 let f:K→K:=fun x=>evalU x (coeffs (K:=K) q)
 let e:K:=mag (f t)*(2:K)⁻¹
 have hM:0<mag (f t):=by
   have h0:f t≠0:=ht
   unfold mag
   split <;> grind
 have hi2:=inv_pos (2:K) (by grind)
 have hE:0<e:=OrderedRing.mul_pos hM hi2
 obtain ⟨δ,hδ,hBound⟩:=KenyonRealRootStability.continuous_local_from_seq sup f (eval_cont _) t e hE
 let r:K:=cap δ (cap ((t-lo)*(2:K)⁻¹) ((hi-t)*(2:K)⁻¹))
 have hr1:=OrderedRing.mul_pos (show 0<t-lo by grind) hi2
 have hr2:=OrderedRing.mul_pos (show 0<hi-t by grind) hi2
 have hc:=cap_props _ _ hr1 hr2
 have hh:=cap_props δ (cap ((t-lo)*(2:K)⁻¹) ((hi-t)*(2:K)⁻¹)) hδ hc.1
 have hR:0<r:=hh.1
 have hRδ:r≤δ:=hh.2.1
 have hR1:r≤(t-lo)*(2:K)⁻¹:=by have h:=hh.2.2;have h2:=hc.2.1;dsimp[r];grind
 have hR2:r≤(hi-t)*(2:K)⁻¹:=by have h:=hh.2.2;have h2:=hc.2.2;dsimp[r];grind
 have hCan:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
 refine ⟨t-r,t+r,by grind,by grind,by grind,?_⟩
 intro x hx1 hx2 hZero
 have hB:=hBound x (by unfold Bound;grind)
 change Bound e (f x-f t) at hB
 have hZ:f x=0:=hZero
 rw[hZ] at hB
 unfold Bound at hB
 have hM2:mag (f t)≤e:=by unfold mag;split <;> grind
 dsimp[e] at hM2
 grind
theorem avoid_list {d:Nat}(sup:SupExists (K:=K))(qs:List (Fin d→Int))(lo hi:K)(h:lo<hi):
 ∃l u:K,lo<l∧l<u∧u<hi∧∀t,l≤t→t≤u→∀q∈qs,q≠(fun _=>0)→evalU t (coeffs (K:=K) q)≠0:=by
 induction qs generalizing lo hi with
 | nil=>
   let l:K:=(3*lo+hi)*(4:K)⁻¹
   let u:K:=(lo+3*hi)*(4:K)⁻¹
   have hi4:=inv_pos (4:K) (by grind)
   have hCan:=Field.mul_inv_cancel (show (4:K)≠0 by grind)
   refine ⟨l,u,?_,?_,?_,?_⟩
   · dsimp[l];have hP:=OrderedRing.mul_pos (show 0<hi-lo by grind) hi4;grind
   · dsimp[l,u];have hP:=OrderedRing.mul_pos (show 0<hi-lo by grind) hi4;grind
   · dsimp[u];have hP:=OrderedRing.mul_pos (show 0<hi-lo by grind) hi4;grind
   · intro t hl hu q hq;exact False.elim (List.not_mem_nil hq)
 | cons q qs ih=>
   by_cases hz:q=(fun _=>0)
   · obtain ⟨l,u,h1,h2,h3,h4⟩:=ih lo hi h
     refine ⟨l,u,h1,h2,h3,?_⟩
     intro t ht1 ht2 r hr hr0
     rcases List.mem_cons.mp hr with he|he
     · exact False.elim (hr0 (he.trans hz))
     · exact h4 t ht1 ht2 r he hr0
   · obtain ⟨l,u,h1,h2,h3,h4⟩:=avoid_one sup q hz lo hi h
     obtain ⟨a,b,ha,hb,hc,hd⟩:=ih l u h2
     refine ⟨a,b,by grind,hb,by grind,?_⟩
     intro t ht1 ht2 r hr hR
     rcases List.mem_cons.mp hr with he|he
     · subst r
       exact h4 t (by grind) (by grind)
     · exact hd t ht1 ht2 r he hR
structure Interval (K:Type)[LT K] where
 lo:K
 hi:K
 lt:lo<hi
def StepSpec {d:Nat}(I J:Interval K)(qs:List (Fin d→Int)):Prop:=
 I.lo<J.lo∧J.hi<I.hi∧∀t,J.lo≤t→t≤J.hi→∀q∈qs,q≠(fun _=>0)→evalU t (coeffs (K:=K) q)≠0
theorem step_exists {d:Nat}(sup:SupExists (K:=K))(I:Interval K)(qs:List (Fin d→Int)):
 ∃J:Interval K,StepSpec I J qs:=by
 obtain ⟨l,u,h1,h2,h3,h4⟩:=avoid_list sup qs I.lo I.hi I.lt
 exact ⟨⟨l,u,h2⟩,h1,h3,h4⟩
noncomputable def next {d:Nat}(sup:SupExists (K:=K))(I:Interval K)(qs:List (Fin d→Int)):Interval K:=
 Classical.choose (step_exists sup I qs)
theorem next_spec {d:Nat}(sup:SupExists (K:=K))(I:Interval K)(qs:List (Fin d→Int)):StepSpec I (next sup I qs) qs:=
 Classical.choose_spec (step_exists sup I qs)
noncomputable def intervals (sup:SupExists (K:=K))(d:Nat):Nat→Interval K
|0=>⟨0,1,by grind⟩
|j+1=>next sup (intervals sup d j) (vectors d j)
theorem interval_step (sup:SupExists (K:=K))(d j:Nat):
 StepSpec (intervals sup d j) (intervals sup d (j+1)) (vectors d j):=next_spec sup _ _
theorem nested (sup:SupExists (K:=K))(d n m:Nat)(h:n≤m):
 (intervals sup d n).lo≤(intervals sup d m).lo∧(intervals sup d m).hi≤(intervals sup d n).hi:=by
 induction m with
 | zero=>
   have he:n=0:=by omega
   subst n
   grind
 | succ m ih=>
   by_cases he:n=m+1
   · subst n;grind
   · have h1:=ih (by omega)
     have h2:=(interval_step sup d m).1
     have h3:=(interval_step sup d m).2.1
     grind
theorem generic_scalar (sup:SupExists (K:=K))(d:Nat):∃t:K,∀q:Fin d→Int,q≠(fun _=>0)→evalU t (coeffs (K:=K) q)≠0:=by
 let S:K→Prop:=fun x=>∃j:Nat,x=(intervals sup d j).lo
 have hN:∃x:K,S x:=⟨(intervals sup d 0).lo,0,rfl⟩
 have hBound:∃b:K,∀x,S x→x≤b:=by
   refine ⟨(intervals sup d 0).hi,?_⟩
   intro x hx
   obtain ⟨j,rfl⟩:=hx
   have h1:=(nested sup d 0 j (by omega)).2
   have h2:=(intervals sup d j).lt
   grind
 obtain ⟨t,hUp,hNear⟩:=sup S hN hBound
 have hInside:∀n:Nat,(intervals sup d n).lo≤t∧t≤(intervals sup d n).hi:=by
   intro n
   refine ⟨hUp _ ⟨n,rfl⟩,?_⟩
   have hB:∀x:K,S x→x≤(intervals sup d n).hi:=by
     intro x hx
     obtain ⟨j,rfl⟩:=hx
     by_cases h:j≤n
     · have h1:=(nested sup d j n h).1
       have h2:=(intervals sup d n).lt
       grind
     · have h1:=(nested sup d n j (by omega)).2
       have h2:=(intervals sup d j).lt
       grind
   by_cases hb:t≤(intervals sup d n).hi
   · exact hb
   · let eps:K:=(t-(intervals sup d n).hi)*(2:K)⁻¹
     have he:0<eps:=OrderedRing.mul_pos (by grind) (inv_pos _ (by grind))
     obtain ⟨x,hx,hX⟩:=hNear eps he
     have hB1:=hB x hx
     have hCan:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
     dsimp[eps] at hX
     grind
 refine ⟨t,?_⟩
 intro q hq
 obtain ⟨N,hN⟩:=bounded_vector d q
 have hmem:=vectors_mem d N q hN
 have hS:=interval_step sup d N
 have hI:=hInside (N+1)
 exact hS.2.2 t hI.1 hI.2 q hmem hq
theorem generic_direction (sup:SupExists (K:=K))(d:Nat)(hd:0<d):
 ∃g:Vec (K:=K) d,g≠(fun _=>0)∧∀q:Fin d→Int,intDot g q=0→q=(fun _=>0):=by
 obtain ⟨t,hT⟩:=generic_scalar sup d
 refine ⟨curve t d,?_,?_⟩
 · intro h
   have he:=congrFun h ⟨0,hd⟩
   change t^0=(0:K) at he
   rw[Semiring.pow_zero] at he
   grind
 · intro q h
   by_cases hq:q=(fun _=>0)
   · exact hq
   · have hNZ:=hT q hq
     rw[intDot_curve] at h
     exact False.elim (hNZ h)
#print axioms all_coeff_zero
#print axioms z_eq_zero
#print axioms sumF_head
#print axioms intDot_curve
#print axioms coeffs_nonzero
#print axioms eval_cont
#print axioms intList_mem
#print axioms vectors_mem
#print axioms bounded_vector
#print axioms cap_props
#print axioms avoid_one
#print axioms avoid_list
#print axioms step_exists
#print axioms next_spec
#print axioms interval_step
#print axioms nested
#print axioms generic_scalar
#print axioms generic_direction
end InradiusDirection

