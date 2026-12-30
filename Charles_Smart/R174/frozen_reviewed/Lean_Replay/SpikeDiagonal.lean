import SpikeRobust
namespace SpikeDiagonal
open Lean.Grind SpikeDiscrete SpikeCluster SpikeRobust
variable {K X T:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
def UniformLimit (f:Nat→X→K)(g:X→K):Prop:=
 ∀e:K,0<e→Ev (fun n=>∀x,-e<f n x-g x∧f n x-g x<e)
def UniformCauchy (f:Nat→X→K):Prop:=
 ∀e:K,0<e→∃N,∀i j,i≥N→j≥N→∀x,-e<f i x-f j x∧f i x-f j x<e
def ConvZero (v:K→K)(a:K):Prop:=∀e:K,0<e→∃d:K,0<d∧∀s,0<s→s<d→-e<v s-a∧v s-a<e
structure Setup (K X T:Type)[Field K][LE K][LT K] where
 o:X
 positive:X
 negative:X
 member: (X→K)→Prop
 inner:X→Prop
 F:T→X→K
 bound:T→K
 c:K
 cpos:0<c
 sourceMember:∀t,member (F t)
 sourceBound:∀t x,-bound t≤F t x∧F t x≤bound t
 sourceSupport:∀t x,¬inner x→F t x=0
 sourceSign:∀t,c≤F t positive∧F t negative≤-c
 low:(X→K)→X→K
 high:(X→K)→X→K
 dl:K→(X→K)→X→K
 du:K→(X→K)→X→K
 gap:∀t,low (F t) o+1≤high (F t) o
 spike:∀t eps η μ,0<eps→0<η→0<μ→∃pins:List X,∃θ:K,
 0<θ∧θ<η∧(∀p,p∈pins→0<F t p)∧
 (∀f,member f→SpikeConditions (F t) f pins (bound t+1) θ η→du eps (F t) o-μ≤dl eps f o)
 perturb:∀t (pins:List X) (η θ:K),0<η→η<1→0<θ→θ<η→(∀p,p∈pins→0<F t p)→
 ∃t', (∀x,F t x-θ≤F t' x∧F t' x≤F t x+2*η)∧∀p,p∈pins→F t' p=F t p+η
def UpperGood (D:Setup K X T)(t:T):Prop:=ConvZero (fun eps=>D.du eps (D.F t) D.o) (D.high (D.F t) D.o)
theorem small_two (a b:K)(ha:0<a)(hb:0<b):∃x:K,0<x∧x<a∧x<b:=by
 let x:=a*b/(a+b+1)
 have hD:0<a+b+1:=by grind
 have h:0<x:=div_pos _ _ (OrderedRing.mul_pos ha hb) hD
 have hE:x*(a+b+1)=a*b:=Field.div_mul_cancel (by grind)
 have h1:=OrderedRing.mul_pos ha (show 0<a+1 by grind)
 have h2:=OrderedRing.mul_pos hb (show 0<b+1 by grind)
 have hx1:x<a:=by
   by_cases h:x<a
   · exact h
   · have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show a≤x by grind) (show 0≤a+b+1 by grind)
     grind
 have hx2:x<b:=by
   by_cases h:x<b
   · exact h
   · have h3:=OrderedRing.mul_le_mul_of_nonneg_right (show b≤x by grind) (show 0≤a+b+1 by grind)
     grind
 exact ⟨x,h,hx1,hx2⟩
structure Stage (D:Setup K X T) where
 prev:T
 next:T
 η:K
 θ:K
 eps:K
 μ:K
 pins:List X
 ηpos:0<η
 ηsmall:η≤1/16
 θpos:0<θ
 θsmall:θ<η/2
 epsPos:0<eps
 epsSmall:eps≤μ
 upper:D.high (D.F prev) D.o-μ≤D.du eps (D.F prev) D.o
 change:∀x,D.F prev x-θ/4≤D.F next x∧D.F next x≤D.F prev x+2*η
 pin:∀p,p∈pins→D.F next p=D.F prev p+η
 robust:∀f,D.member f→SpikeConditions (D.F prev) f pins (D.bound prev+1) θ (η/2)→
     D.du eps (D.F prev) D.o-μ≤D.dl eps f D.o
theorem stage_exists (D:Setup K X T)(hGood:∀t,UpperGood D t)(t:T)(μ cap:K)(hμ:0<μ)(hcap:0<cap):
 ∃s:Stage D,s.prev=t∧s.μ=μ∧s.η≤μ∧s.η≤cap:=by
 obtain ⟨h,hh,h1,h2⟩:=small_two μ cap hμ hcap
 obtain ⟨η,hη,hη1,hη2⟩:=small_two h (1/16) hh (by grind)
 obtain ⟨δ,hδ,hApprox⟩:=hGood t μ hμ
 obtain ⟨eps,heps,heps1,heps2⟩:=small_two δ μ hδ hμ
 have hAp:=hApprox eps heps heps1
 obtain ⟨pins,θ,hθ,hθ2,hPins,hRob⟩:=D.spike t eps (η/2) μ heps (div_pos _ _ hη (by grind)) hμ
 obtain ⟨t',hCh,hP⟩:=D.perturb t pins η (θ/4) hη (by grind) (div_pos _ _ hθ (by grind)) (by grind) hPins
 let s:Stage D:=⟨t,t',η,θ,eps,μ,pins,hη,by grind,hθ,hθ2,heps,by grind,by grind,hCh,hP,hRob⟩
 exact ⟨s,rfl,rfl,by dsimp[s];grind,by dsimp[s];grind⟩
noncomputable def cap (a b:K):K:=(a*b/(a+b+1))/16
theorem cap_bounds (a b:K)(ha:0<a)(hb:0<b):0<cap a b∧16*cap a b≤a∧16*cap a b≤b:=by
 unfold cap
 have h:=div_pos _ _ (OrderedRing.mul_pos ha hb) (show 0<a+b+1 by grind)
 have hh:=div_pos _ _ h (show (0:K)<16 by grind)
 have hCan:(a*b/(a+b+1))*(a+b+1)=a*b:=Field.div_mul_cancel (by grind)
 have h1:a*b/(a+b+1)≤a:=by
   by_cases he:a*b/(a+b+1)≤a
   · exact he
   · have hm:=OrderedRing.mul_lt_mul_of_pos_right (show a<a*b/(a+b+1) by grind) (show 0<a+b+1 by grind)
     have hP:=OrderedRing.mul_pos ha (show 0<a+1 by grind)
     grind
 have h2:a*b/(a+b+1)≤b:=by
   by_cases he:a*b/(a+b+1)≤b
   · exact he
   · have hm:=OrderedRing.mul_lt_mul_of_pos_right (show b<a*b/(a+b+1) by grind) (show 0<a+b+1 by grind)
     have hP:=OrderedRing.mul_pos hb (show 0<b+1 by grind)
     grind
 grind
noncomputable def stages (D:Setup K X T)(hGood:∀t,UpperGood D t)(t:T)(μ:Nat→K)(hμ:∀n,0<μ n):Nat→Stage D
 | 0=>Classical.choose (stage_exists D hGood t (μ 0) 1 (hμ 0) (by grind))
 | n+1=>
   let s:=stages D hGood t μ hμ n
   Classical.choose (stage_exists D hGood s.next (μ (n+1)) (cap s.η s.θ) (hμ _) (cap_bounds _ _ s.ηpos s.θpos).1)
theorem stages_spec (D:Setup K X T)(hGood:∀t,UpperGood D t)(t:T)(μ:Nat→K)(hμ:∀n,0<μ n):
 let S:=stages D hGood t μ hμ
 (∀n,(S n).μ=μ n∧(S n).η≤μ n)∧
 (∀n,(S (n+1)).prev=(S n).next∧16*(S (n+1)).η≤(S n).η∧16*(S (n+1)).η≤(S n).θ):=by
 dsimp
 let S:=stages D hGood t μ hμ
 constructor
 · intro n
   cases n with
   | zero=>
     have h:=Classical.choose_spec (stage_exists D hGood t (μ 0) 1 (hμ 0) (by grind))
     exact ⟨h.2.1,h.2.2.1⟩
   | succ n=>
     let s:=S n
     have h:=Classical.choose_spec (stage_exists D hGood s.next (μ (n+1)) (cap s.η s.θ) (hμ _) (cap_bounds _ _ s.ηpos s.θpos).1)
     exact ⟨h.2.1,h.2.2.1⟩
 · intro n
   let s:=S n
   let v:=S (n+1)
   have h:=Classical.choose_spec (stage_exists D hGood s.next (μ (n+1)) (cap s.η s.θ) (hμ _) (cap_bounds _ _ s.ηpos s.θpos).1)
   have hprev:v.prev=s.next:=h.1
   have hη:v.η≤cap s.η s.θ:=h.2.2.2
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hη (show 0≤(16:K) by grind)
   have hB:=cap_bounds _ _ s.ηpos s.θpos
   exact ⟨hprev,Std.le_trans hM hB.2.1,Std.le_trans hM hB.2.2⟩
#print axioms SpikeDiagonal.stage_exists
#print axioms SpikeDiagonal.stages_spec

def sequenceF (D:Setup K X T)(S:Nat→Stage D)(n:Nat):X→K:=D.F (S n).prev
theorem step_bound (D:Setup K X T)(S:Nat→Stage D)
 (hLink:∀n,(S (n+1)).prev=(S n).next)(n:Nat)(x:X):
 -2*(S n).η≤sequenceF D S (n+1) x-sequenceF D S n x∧
 sequenceF D S (n+1) x-sequenceF D S n x≤2*(S n).η:=by
 unfold sequenceF
 rw[hLink n]
 have h:=(S n).change x
 have h2:=(S n).θsmall
 have h3:=(S n).ηpos
 grind
theorem finite_tail (D:Setup K X T)(S:Nat→Stage D)
 (hLink:∀n,(S (n+1)).prev=(S n).next)
 (hRatio:∀n,16*(S (n+1)).η≤(S n).η)(i n:Nat)(hi:i≤n)(x:X):
 -(3*(S i).η-(S n).η)≤sequenceF D S (n+1) x-sequenceF D S i x∧
 sequenceF D S (n+1) x-sequenceF D S i x≤3*(S i).η-(S n).η:=by
 induction n with
 | zero=>
   have he:i=0:=by omega
   subst i
   have h:=step_bound D S hLink 0 x
   grind
 | succ n ih=>
   by_cases he:i=n+1
   · subst i
     have h:=step_bound D S hLink (n+1) x
     grind
   · have h0:=ih (by omega)
     have h1:=step_bound D S hLink (n+1) x
     have h2:=hRatio n
     have h3:=(S (n+1)).ηpos
     grind
theorem any_tail (D:Setup K X T)(S:Nat→Stage D)
 (hLink:∀n,(S (n+1)).prev=(S n).next)
 (hRatio:∀n,16*(S (n+1)).η≤(S n).η)(i j:Nat)(hi:i≤j)(x:X):
 -3*(S i).η≤sequenceF D S j x-sequenceF D S i x∧
 sequenceF D S j x-sequenceF D S i x≤3*(S i).η:=by
 by_cases he:i=j
 · subst j
   have h:=(S i).ηpos
   grind
 · cases j with
   | zero=>omega
   | succ n=>
     have h:=finite_tail D S hLink hRatio i n (by omega) x
     have h1:=(S n).ηpos
     grind
theorem uniform_cauchy (D:Setup K X T)(S:Nat→Stage D)
 (hLink:∀n,(S (n+1)).prev=(S n).next)(hRatio:∀n,16*(S (n+1)).η≤(S n).η)
 (μ:Nat→K)(hEta:∀n,(S n).η≤μ n)(hMu:Lim μ 0):
 UniformCauchy (sequenceF D S):=by
 intro e he
 obtain ⟨N,hN⟩:=hMu (e/3) (div_pos _ _ he (by grind))
 refine ⟨N,?_⟩
 intro i j hi hj x
 by_cases h:i≤j
 · have h1:=any_tail D S hLink hRatio i j h x
   have h2:=hN i hi
   have h3:=hEta i
   grind
 · have h1:=any_tail D S hLink hRatio j i (by omega) x
   have h2:=hN j hj
   have h3:=hEta j
   grind
theorem tail_limit (D:Setup K X T)(S:Nat→Stage D)
 (hLink:∀n,(S (n+1)).prev=(S n).next)(hRatio:∀n,16*(S (n+1)).η≤(S n).η)
 (f:X→K)(hF:UniformLimit (sequenceF D S) f)(i:Nat)(x:X):
 -3*(S i).η≤f x-sequenceF D S i x∧f x-sequenceF D S i x≤3*(S i).η:=by
 constructor
 · by_cases h:-3*(S i).η≤f x-sequenceF D S i x
   · exact h
   · let e:K:=sequenceF D S i x-f x-3*(S i).η
     have he:0<e:=by unfold e;grind
     obtain ⟨N,hN⟩:=hF e he
     have hL:=hN (max i N) (by omega) x
     have hT:=any_tail D S hLink hRatio i (max i N) (by omega) x
     unfold e at hL
     grind
 · by_cases h:f x-sequenceF D S i x≤3*(S i).η
   · exact h
   · let e:K:=f x-sequenceF D S i x-3*(S i).η
     have he:0<e:=by unfold e;grind
     obtain ⟨N,hN⟩:=hF e he
     have hL:=hN (max i N) (by omega) x
     have hT:=any_tail D S hLink hRatio i (max i N) (by omega) x
     unfold e at hL
     grind
theorem persistent_spike (D:Setup K X T)(S:Nat→Stage D)
 (hLink:∀n,(S (n+1)).prev=(S n).next)
 (hRatio:∀n,16*(S (n+1)).η≤(S n).η∧16*(S (n+1)).η≤(S n).θ)
 (f:X→K)(hf:D.member f)(hF:UniformLimit (sequenceF D S) f)(n:Nat):
 D.low (sequenceF D S n) D.o+1-2*(S n).μ≤D.dl (S n).eps f D.o:=by
 have hTail:=fun x=>tail_limit D S hLink (fun j=>(hRatio j).1) f hF n x
 have hNext:=fun x=>tail_limit D S hLink (fun j=>(hRatio j).1) f hF (n+1) x
 have hCond:SpikeConditions (D.F (S n).prev) f (S n).pins (D.bound (S n).prev+1) (S n).θ ((S n).η/2):=by
   refine ⟨?_,?_,?_⟩
   · intro x
     have hT:=hTail x
     have hB:=D.sourceBound (S n).prev x
     have hE:=(S n).ηsmall
     unfold sequenceF at hT
     grind
   · intro x
     have hT:=hNext x
     unfold sequenceF at hT
     rw[hLink n] at hT
     have hR:=(hRatio n).2
     have hCh:=(S n).change x
     have h0:=(S n).θpos
     grind
   · intro p hp
     have hT:=hNext p
     unfold sequenceF at hT
     rw[hLink n] at hT
     have hR:=(hRatio n).1
     have hP:=(S n).pin p hp
     have h0:=(S n).ηpos
     grind
 have hRob:=(S n).robust f hf hCond
 have hUpper:=(S n).upper
 have hG:=D.gap (S n).prev
 unfold sequenceF
 grind
#print axioms SpikeDiagonal.uniform_cauchy
#print axioms SpikeDiagonal.tail_limit
#print axioms SpikeDiagonal.persistent_spike

structure ContinuumData (D:Setup K X T) where
 Sol:(X→K)→(X→K)→Prop
 complete:∀f:Nat→X→K,UniformCauchy f→∃g,UniformLimit f g
 closed:∀f:Nat→X→K,∀g,(∀n,D.member (f n))→UniformLimit f g→D.member g
 lowSol:∀f,D.member f→Sol f (D.low f)
 highSol:∀f,D.member f→Sol f (D.high f)
 extremal:∀f u,D.member f→Sol f u→∀x,D.low f x≤u x∧u x≤D.high f x
 compact:∀f u:Nat→X→K,∀g,(∀n,D.member (f n))→(∀n,Sol (f n) (u n))→UniformLimit f g→
   ∃i:Nat→Nat,∃v:X→K,(∀n,n≤i n)∧UniformLimit (fun n=>u (i n)) v∧Sol g v
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem uniform_subseq (f:Nat→X→K)(g:X→K)(i:Nat→Nat)(hi:∀n,n≤i n)
 (h:UniformLimit f g):UniformLimit (fun n=>f (i n)) g:=by
 intro e he
 obtain ⟨N,hN⟩:=h e he
 exact ⟨N,fun n hn=>hN (i n) (by have:=hi n;omega)⟩
theorem lower_stability (D:Setup K X T)(C:ContinuumData D)(fn:Nat→X→K)(f:X→K)
 (hM:∀n,D.member (fn n))(hf:D.member f)(hL:UniformLimit fn f)(δ:K)(hδ:0<δ):
 Ev (fun n=>D.low f D.o-δ≤D.low (fn n) D.o):=by
 classical
 by_cases h:Ev (fun n=>D.low f D.o-δ≤D.low (fn n) D.o)
 · exact h
 · exfalso
   have hBad:∀n:Nat,∃i,i≥n∧D.low (fn i) D.o<D.low f D.o-δ:=by
     intro n
     by_cases hh:∃i,i≥n∧D.low (fn i) D.o<D.low f D.o-δ
     · exact hh
     · exfalso
       apply h
       refine ⟨n,?_⟩
       intro i hi
       by_cases he:D.low f D.o-δ≤D.low (fn i) D.o
       · exact he
       · exact False.elim (hh ⟨i,hi,by grind⟩)
   let i:=fun n=>Classical.choose (hBad n)
   have hI:∀n,n≤i n:=fun n=>(Classical.choose_spec (hBad n)).1
   have hV:∀n,D.low (fn (i n)) D.o<D.low f D.o-δ:=fun n=>(Classical.choose_spec (hBad n)).2
   obtain ⟨j,v,hJ,hU,hSol⟩:=C.compact (fun n=>fn (i n)) (fun n=>D.low (fn (i n))) f
     (fun n=>hM (i n)) (fun n=>C.lowSol _ (hM (i n))) (uniform_subseq _ _ _ hI hL)
   have hExt: D.low f D.o≤v D.o:=(C.extremal f v hf hSol D.o).1
   obtain ⟨N,hN⟩:=hU δ hδ
   have hh:=hN N (by omega) D.o
   have hBadN:=hV (j N)
   dsimp at hh
   grind
theorem persistent_continuum_gap (D:Setup K X T)(C:ContinuumData D)(fn:Nat→X→K)(f:X→K)
 (hM:∀n,D.member (fn n))(hf:D.member f)(hL:UniformLimit fn f)
 (hGap:∀n,D.low (fn n) D.o+1≤D.high (fn n) D.o):
 D.low f D.o+1≤D.high f D.o:=by
 obtain ⟨i,v,hi,hU,hSol⟩:=C.compact fn (fun n=>D.high (fn n)) f hM (fun n=>C.highSol _ (hM n)) hL
 have hExt: v D.o≤D.high f D.o:=(C.extremal f v hf hSol D.o).2
 by_cases h:D.low f D.o+1≤D.high f D.o
 · exact h
 · exfalso
   let e:K:=(D.low f D.o+1-v D.o)/3
   have he:0<e:=div_pos _ _ (by grind) (by grind)
   obtain ⟨N,hN⟩:=lower_stability D C fn f hM hf hL e he
   obtain ⟨J,hJ⟩:=hU e he
   let n:=max N J
   have hNn:N≤n:=by unfold n;omega
   have hLw:=hN (i n) (Nat.le_trans hNn (hi n))
   have hUh:=hJ n (by unfold n;omega) D.o
   have hG:=hGap (i n)
   dsimp at hUh
   unfold e at *
   grind
theorem support_sign_limit (D:Setup K X T)(fn:Nat→X→K)(f:X→K)
 (hL:UniformLimit fn f)
 (hS:∀n x,¬D.inner x→fn n x=0)
 (hP:∀n,D.c≤fn n D.positive∧fn n D.negative≤-D.c):
 (∀x,¬D.inner x→f x=0)∧D.c≤f D.positive∧f D.negative≤-D.c:=by
 constructor
 · intro x hx
   by_cases h:f x=0
   · exact h
   · by_cases hp:0<f x
     · obtain ⟨N,hN⟩:=hL (f x) hp
       have hV:=hN N (by omega) x
       rw[hS N x hx] at hV
       grind
     · obtain ⟨N,hN⟩:=hL (-f x) (by grind)
       have hV:=hN N (by omega) x
       rw[hS N x hx] at hV
       grind
 · constructor
   · by_cases h:D.c≤f D.positive
     · exact h
     · obtain ⟨N,hN⟩:=hL (D.c-f D.positive) (by grind)
       have hV:=hN N (by omega) D.positive
       have hP':=(hP N).1
       grind
   · by_cases h:f D.negative≤-D.c
     · exact h
     · obtain ⟨N,hN⟩:=hL (f D.negative+D.c) (by grind)
       have hV:=hN N (by omega) D.negative
       have hP':=(hP N).2
       grind
def Counterexample (D:Setup K X T)(f:X→K):Prop:=
 D.member f∧(∀x,¬D.inner x→f x=0)∧0<f D.positive∧f D.negative<0∧
 D.low f D.o+1≤D.high f D.o∧
 ¬(ConvZero (fun eps=>D.dl eps f D.o) (D.low f D.o)∧ConvZero (fun eps=>D.du eps f D.o) (D.high f D.o))
theorem full_diagonal_counterexample (D:Setup K X T)(C:ContinuumData D)(t0:T)(μ:Nat→K)
 (hμ:∀n,0<μ n)(hμLim:Lim μ 0):∃f,Counterexample D f:=by
 classical
 by_cases hGood:∀t,UpperGood D t
 · let S:=stages D hGood t0 μ hμ
   have hSpec:=stages_spec D hGood t0 μ hμ
   have hLink:∀n,(S (n+1)).prev=(S n).next:=fun n=>(hSpec.2 n).1
   have hRatio:∀n,16*(S (n+1)).η≤(S n).η∧16*(S (n+1)).η≤(S n).θ:=fun n=>(hSpec.2 n).2
   have hEta:∀n,(S n).η≤μ n:=fun n=>(hSpec.1 n).2
   have hM:∀n,D.member (sequenceF D S n):=fun n=>D.sourceMember (S n).prev
   obtain ⟨f,hL⟩:=C.complete _ (uniform_cauchy D S hLink (fun n=>(hRatio n).1) μ hEta hμLim)
   have hf:=C.closed _ f hM hL
   have hSign:=support_sign_limit D _ f hL (fun n x hx=>D.sourceSupport (S n).prev x hx) (fun n=>D.sourceSign (S n).prev)
   have hGap:=persistent_continuum_gap D C (sequenceF D S) f hM hf hL (fun n=>D.gap (S n).prev)
   refine ⟨f,hf,hSign.1,by have:=D.cpos;grind,by have:=D.cpos;grind,hGap,?_⟩
   intro hConv
   obtain ⟨r,hr,hConvR⟩:=hConv.1 (1/4) (by grind)
   obtain ⟨N,hN⟩:=lower_stability D C _ f hM hf hL (1/4) (by grind)
   obtain ⟨J,hJ⟩:=hμLim (1/8) (by grind)
   obtain ⟨H,hH⟩:=hμLim r hr
   let n:=max N (max J H)
   have hMU:μ n<1/8:=by have hh:=hJ n (by unfold n;omega);grind
   have hMR:μ n<r:=by have hh:=hH n (by unfold n;omega);grind
   have hMuEq:(S n).μ=μ n:=(hSpec.1 n).1
   have hE:(S n).eps≤μ n:=by rw[←hMuEq];exact (S n).epsSmall
   have hD:=hConvR (S n).eps (S n).epsPos (by grind)
   have hLo:=hN n (by unfold n;omega)
   have hSp:=persistent_spike D S hLink hRatio f hf hL n
   grind
 · have hBad:∃t,¬UpperGood D t:=by
     by_cases hh:∃t,¬UpperGood D t
     · exact hh
     · exfalso
       apply hGood
       intro t
       by_cases h:UpperGood D t
       · exact h
       · exact False.elim (hh ⟨t,h⟩)
   obtain ⟨t,ht⟩:=hBad
   have hS:=D.sourceSign t
   refine ⟨D.F t,D.sourceMember t,D.sourceSupport t,by have:=D.cpos;grind,
     by have:=D.cpos;grind,D.gap t,?_⟩
   intro h
   exact ht h.2
end SpikeDiagonal
#print axioms SpikeDiagonal.lower_stability
#print axioms SpikeDiagonal.persistent_continuum_gap
#print axioms SpikeDiagonal.full_diagonal_counterexample

