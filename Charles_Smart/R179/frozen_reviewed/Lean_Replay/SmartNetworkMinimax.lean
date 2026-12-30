import SmartNetworkCriterion
namespace SmartNetworkMinimax
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem finite_common_positive {n:Nat}(P:Fin n→K→Prop)
 (h:∀i,∃r:K,0<r∧∀t:K,0<t→t<r→P i t):
 ∃r:K,0<r∧∀t:K,0<t→t<r→∀i,P i t:=by
 induction n with
 | zero=>exact ⟨1,by grind,fun _ _ _ i=>Fin.elim0 i⟩
 | succ n ih=>
   obtain ⟨r0,h0,hP0⟩:=h 0
   obtain ⟨r1,h1,hP1⟩:=ih (fun i t=>P ⟨i.val+1,by omega⟩ t) (fun i=>h _)
   obtain ⟨r,hr,hlt0,hlt1⟩:=minpos r0 r1 h0 h1
   refine ⟨r,hr,?_⟩
   intro t ht htr i
   by_cases hi:i.val=0
   · have he:i=0:=Fin.ext hi
     rw[he]
     exact hP0 t ht (by grind)
   · let j:Fin n:=⟨i.val-1,by omega⟩
     have he:(⟨j.val+1,by omega⟩:Fin (n+1))=i:=Fin.ext (by dsimp[j];omega)
     have hh:=hP1 t ht (by grind) j
     rw[he] at hh
     exact hh
def moved {d:Nat}(z e:Vec (K:=K) d)(t:K):Vec (K:=K) d:=fun i=>z i-t*e i
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem move_energy {d:Nat}(z e c:Vec (K:=K) d)(t r2:K):
 fball c r2 (moved z e t)=fball c r2 z-2*t*dot (fun i=>z i-c i) e+t*t*dot e e:=by
 unfold fball distSq dot
 have he:(fun i=>(moved z e t i-c i)*(moved z e t i-c i))=
   (fun i=>(z i-c i)*(z i-c i)-2*t*((z i-c i)*e i)+t*t*(e i*e i)):=by
   funext i;unfold moved;grind
 rw[he,sum_add,sum_sub,sumV_mul_left,sumV_mul_left];grind
theorem active_descent (f q a b:K)(hf:f≤q)(hb:0≤b)(h: f=q→0<a):
 ∃r:K,0<r∧∀t:K,0<t→t<r→f-2*t*a+t*t*b<q:=by
 classical
 by_cases he:f=q
 · have ha:=h he
   let r:=a/(b+1)
   have hr:0<r:=positive_div _ _ ha (by grind)
   refine ⟨r,hr,?_⟩
   intro t ht htr
   have hm:=OrderedRing.mul_lt_mul_of_pos_right htr (by grind:0<b+1)
   have heq:r*(b+1)=a:=by unfold r;grind
   rw[heq] at hm
   have hta:t*b<a:=by grind
   have hm2:=OrderedRing.mul_lt_mul_of_pos_left hta ht
   have hta':0<t*a:=OrderedRing.mul_pos ht ha
   grind
 · let C:=if a<0 then -a else a
   have hC:0≤C∧a≤C∧-a≤C:=by unfold C;split <;> grind
   let D:=2*C+b+1
   have hD:0<D:=by unfold D C;grind
   let gap:=q-f
   have hg:0<gap:=by unfold gap;grind
   obtain ⟨r,hr,hr1,hr2⟩:=minpos 1 (gap/D) (by grind) (positive_div _ _ hg hD)
   refine ⟨r,hr,?_⟩
   intro t ht htr
   have ht1:t≤1:=by grind
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hC.2.2 (by grind:0≤2*t)
   have hm2:=OrderedRing.mul_le_mul_of_nonneg_right ht1 hb
   have hm3:=OrderedRing.mul_le_mul_of_nonneg_left hm2 (by grind:0≤t)
   have hlt:t<gap/D:=by grind
   have hmul:=OrderedRing.mul_lt_mul_of_pos_right hlt hD
   have hEq:(gap/D)*D=gap:=by grind
   rw[hEq] at hmul
   unfold gap D C at hmul
   grind
theorem active_no_separation {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)
 (z:Vec (K:=K) d)(q:K)
 (hmax:∀i,fball (c i) (r2 i) z≤q)
 (hmin:∀w,∃i,q≤fball (c i) (r2 i) w):
 ¬∃e:Vec (K:=K) d,∀i,fball (c i) (r2 i) z=q→0<dot (fun k=>z k-c i k) e:=by
 rintro ⟨e,hsep⟩
 have hn:=dot_nonneg e
 have hlocal:∀i,∃r:K,0<r∧∀t:K,0<t→t<r→fball (c i) (r2 i) (moved z e t)<q:=by
   intro i
   obtain ⟨r,hr,hh⟩:=active_descent (fball (c i) (r2 i) z) q (dot (fun k=>z k-c i k) e) (dot e e) (hmax i) hn (hsep i)
   refine ⟨r,hr,?_⟩
   intro t ht htr
   rw[move_energy];exact hh t ht htr
 obtain ⟨r,hr,hall⟩:=finite_common_positive _ hlocal
 let t:=r/2
 have ht:0<t:=positive_div _ _ hr (by grind)
 have htr:t<r:=by unfold t;grind
 obtain ⟨i,hi⟩:=hmin (moved z e t)
 have hh:=hall t ht htr i
 grind
theorem active_centers_weights {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)
 (z:Vec (K:=K) d)(q:K)
 (hmax:∀i,fball (c i) (r2 i) z≤q)
 (hmin:∀w,∃i,q≤fball (c i) (r2 i) w)
 (hsep: (∃a:Fin n→K,(∀j,0≤a j)∧sumV a=1∧
    (∀k,sumV (fun j=>a j*c j k)=z k)∧(∀j,a j≠0→fball (c j) (r2 j) z=q))∨
    (∃e:Vec (K:=K) d,∀j,fball (c j) (r2 j) z=q→0<dot (fun k=>z k-c j k) e)):
 ∃a:Fin n→K,(∀j,0≤a j)∧sumV a=1∧
    (∀k,sumV (fun j=>a j*c j k)=z k)∧sumV (fun j=>a j*fball (c j) (r2 j) z)=q:=by
 obtain ⟨a,ha,hs,hb,hactive⟩|hsep:=hsep
 · refine ⟨a,ha,hs,hb,?_⟩
   have he:(fun j=>a j*fball (c j) (r2 j) z)=(fun j=>q*a j):=by
     funext j
     by_cases hh:a j=0
     · rw[hh];grind
     · rw[hactive j hh];grind
   rw[he,sumV_mul_left,hs];grind
 · exact False.elim (active_no_separation c r2 z q hmax hmin hsep)
#print axioms SmartNetworkMinimax.active_centers_weights
def ActiveWeights {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)(z:Vec (K:=K) d)(q:K)(a:Fin n→K):Prop:=
 (∀j,0≤a j)∧sumV a=1∧∀j,a j≠0→fball (c j) (r2 j) z=q
def center {d n:Nat}(c:Fin n→Vec (K:=K) d)(a:Fin n→K):Vec (K:=K) d:=fun k=>sumV (fun j=>a j*c j k)
noncomputable def weightsStep {n:Nat}(a:Fin n→K)(j:Fin n)(t:K):Fin n→K:=fun k=>(1-t)*a k+(if k=j then t else 0)
theorem weights_step_active {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)(z:Vec (K:=K) d)(q:K)(a:Fin n→K)
 (ha:ActiveWeights c r2 z q a)(j:Fin n)(hj:fball (c j) (r2 j) z=q)(t:K)(ht:0≤t)(ht1:t≤1):
 ActiveWeights c r2 z q (weightsStep a j t):=by
 refine ⟨?_,?_,?_⟩
 · intro k
   have hp:=OrderedRing.mul_nonneg (by grind:0≤1-t) (ha.1 k)
   unfold weightsStep
   split <;> grind
 · unfold weightsStep
   rw[sum_add,sumV_mul_left,ha.2.1,sum_single];grind
 · intro k hk
   by_cases he:k=j
   · rw[he];exact hj
   · apply ha.2.2 k
     intro hh
     unfold weightsStep at hk
     rw[if_neg he,hh] at hk
     grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weights_step_center {d n:Nat}(c:Fin n→Vec (K:=K) d)(a:Fin n→K)(j:Fin n)(t:K):
 center c (weightsStep a j t)=(fun k=>center c a k+t*(c j k-center c a k)):=by
 funext k
 unfold center weightsStep
 have he:(fun i=>((1-t)*a i+(if i=j then t else 0))*c i k)=
   (fun i=>(1-t)*(a i*c i k)+(if i=j then t*c j k else 0)):=by
   funext i
   by_cases hi:i=j
   · subst i;simp;grind
   · simp[hi];grind
 rw[he,sum_add,sumV_mul_left,sum_single];grind
theorem projection_inequality {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)(z:Vec (K:=K) d)(q:K)(a:Fin n→K)
 (ha:ActiveWeights c r2 z q a)(hnear:∀b,ActiveWeights c r2 z q b→distSq z (center c a)≤distSq z (center c b))
 (j:Fin n)(hj:fball (c j) (r2 j) z=q):
 dot (fun k=>z k-center c a k) (fun k=>c j k-center c a k)≤0:=by
 let p:=center c a
 let e:=fun k=>c j k-p k
 let A:=dot (fun k=>z k-p k) e
 let B:=dot e e
 have hB:0≤B:=dot_nonneg e
 by_cases hA:A≤0
 · exact hA
 · obtain ⟨r,hr,hh⟩:=active_descent (0:K) 0 A B (by grind) hB (by intro;grind)
   obtain ⟨t,ht,ht1,htr⟩:=minpos 1 r (by grind) hr
   have hstep:=weights_step_active c r2 z q a ha j hj t (by grind) (by grind)
   have hcost:=hnear _ hstep
   rw[weights_step_center] at hcost
   have hd:distSq z (fun k=>p k+t*e k)=distSq z p-2*t*A+t*t*B:=by
     have hex:=move_energy p e z (-t) 0
     unfold fball at hex
     have he:moved p e (-t)=(fun k=>p k+t*e k):=by funext k;unfold moved;grind
     rw[he,distSymm (fun k=>p k+t*e k) z,distSymm p z] at hex
     have ha':dot (fun k=>p k-z k) e= -A:=by
       unfold A dot
       have he:(fun k=>(p k-z k)*e k)=(fun k=>(-1)*((z k-p k)*e k)):=by funext k;grind
       rw[he,sumV_mul_left];grind
     rw[ha'] at hex
     have heB:dot e e=B:=rfl
     rw[heB] at hex
     grind
   change distSq z p≤distSq z (fun k=>p k+t*e k) at hcost
   rw[hd] at hcost
   have hb:=hh t ht htr
   grind
theorem active_separation_or_center {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)(z:Vec (K:=K) d)(q:K)
 (hnear:∃a,ActiveWeights c r2 z q a∧∀b,ActiveWeights c r2 z q b→distSq z (center c a)≤distSq z (center c b)):
 (∃a:Fin n→K,(∀j,0≤a j)∧sumV a=1∧
    (∀k,sumV (fun j=>a j*c j k)=z k)∧(∀j,a j≠0→fball (c j) (r2 j) z=q))∨
    (∃e:Vec (K:=K) d,∀j,fball (c j) (r2 j) z=q→0<dot (fun k=>z k-c j k) e):=by
 obtain ⟨a,ha,hnear⟩:=hnear
 by_cases he:center c a=z
 · left
   refine ⟨a,ha.1,ha.2.1,?_,ha.2.2⟩
   intro k
   exact congrFun he k
 · right
   let p:=center c a
   let e:=fun k=>z k-p k
   have hnn:0<dot e e:=by
     have hh:dot e e=distSq z p:=rfl
     rw[hh]
     by_cases h:0<distSq z p
     · exact h
     · have hz:=distZero z p (by grind)
       exact False.elim (he hz.symm)
   refine ⟨e,?_⟩
   intro j hj
   have hp:=projection_inequality c r2 z q a ha hnear j hj
   have heq:dot (fun k=>z k-c j k) e=dot e e-dot (fun k=>c j k-p k) e:=by
     unfold dot
     rw[←sum_sub]
     congr 1
     funext k
     unfold e;grind
   have hp':dot (fun k=>c j k-p k) e≤0:=by rw[dot_symm];exact hp
   rw[heq];grind
theorem active_weights_from_projection {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)
 (z:Vec (K:=K) d)(q:K)
 (hmax:∀i,fball (c i) (r2 i) z≤q)
 (hmin:∀w,∃i,q≤fball (c i) (r2 i) w)
 (hnear:∃a,ActiveWeights c r2 z q a∧∀b,ActiveWeights c r2 z q b→distSq z (center c a)≤distSq z (center c b)):
 ∃a:Fin n→K,(∀j,0≤a j)∧sumV a=1∧
    (∀k,sumV (fun j=>a j*c j k)=z k)∧sumV (fun j=>a j*fball (c j) (r2 j) z)=q:=
 active_centers_weights c r2 z q hmax hmin (active_separation_or_center c r2 z q hnear)
#print axioms SmartNetworkMinimax.active_weights_from_projection
theorem single_active_weight {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)(z:Vec (K:=K) d)(q:K)
 (j:Fin n)(hj:fball (c j) (r2 j) z=q):∃a,ActiveWeights c r2 z q a:=by
 let a:Fin n→K:=fun i=>if i=j then 1 else 0
 refine ⟨a,?_,?_,?_⟩
 · intro i;unfold a;split <;> grind
 · unfold a;rw[sum_single]
 · intro i hi
   by_cases he:i=j
   · rw[he];exact hj
   · unfold a at hi;rw[if_neg he] at hi;exact False.elim (hi rfl)
theorem minimax_certificate {d n:Nat}(c:Fin n→Vec (K:=K) d)(r2:Fin n→K)
 (x0 z:Vec (K:=K) d)(q:K)(hx:∀i,Ball (c i) (r2 i) x0)
 (hmax:∀i,fball (c i) (r2 i) z≤q)
 (hmin:∀w,∃i,q≤fball (c i) (r2 i) w)
 (hproj:(∃a,ActiveWeights c r2 z q a)→∃a,ActiveWeights c r2 z q a∧
    ∀b,ActiveWeights c r2 z q b→distSq z (center c a)≤distSq z (center c b)):
 ∃(eta:K)(a:Fin n→K),0≤eta∧(∀j,0≤a j)∧sumV a=1∧
      (∀k,sumV (fun j=>a j*c j k)=z k)∧
      (∀j,fball (c j) (r2 j) z≤ -eta)∧
      sumV (fun j=>a j*fball (c j) (r2 j) z)= -eta:=by
 obtain ⟨j,hj⟩:=hmin z
 have he:fball (c j) (r2 j) z=q:=by have:=hmax j;grind
 have hnon:=single_active_weight c r2 z q j he
 obtain ⟨a,ha,hs,hb,hw⟩:=active_weights_from_projection c r2 z q hmax hmin (hproj hnon)
 obtain ⟨i,hi⟩:=hmin x0
 have hxx:=hx i
 unfold Ball at hxx
 unfold fball at hi
 have hq:0≤-q:=by grind
 exact ⟨-q,a,hq,ha,hs,hb,fun j=>by have:=hmax j;grind,by grind⟩
#print axioms SmartNetworkMinimax.minimax_certificate
end Field
end SmartNetworkMinimax
