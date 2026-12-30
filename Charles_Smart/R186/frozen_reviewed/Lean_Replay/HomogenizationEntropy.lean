import HomogenizationLog
namespace HomogenizationEntropy
open Lean.Grind HomogenizationLog
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem log_one (L:LogData K):L.log 1=0:=by
 have h:=L.mul 1 1 (by grind) (by grind)
 grind
theorem inv_pos (a:K)(ha:0<a):0<a⁻¹:=by
 have he:=Field.mul_inv_cancel (show a≠0 by grind)
 by_cases h:0<a⁻¹
 · exact h
 · have h1:a⁻¹≤0:=by grind
   have h2:=OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0≤a by grind) h1
   grind
theorem entropy_term (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (q p:K)(hq:0<q)(hp:0<p):
 q*(L.log q-L.log p)≥q-p:=by
 let r:=p*q⁻¹
 have hr:0<r:=OrderedRing.mul_pos hp (inv_pos q hq)
 have he:q*r=p:=by unfold r;have h:=Field.mul_inv_cancel (show q≠0 by grind);grind
 have hl:=L.mul q r hq hr
 rw[he] at hl
 have ht:=tangent r hr
 have hm:=OrderedRing.mul_le_mul_of_nonneg_left ht (show 0≤q by grind)
 have he1:q*(r-1)=p-q:=by grind
 have he2:q*(L.log q-L.log p)= -(q*L.log r):=by rw[hl];grind
 rw[he1] at hm
 rw[he2]
 grind
theorem bernoulli_cost (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (h theta:K)(hh:2*h=1)(ht:0≤theta)(hu:theta<1):
 h*(1+theta)*L.log (1+theta)+h*(1-theta)*L.log (1-theta)≤theta*theta:=by
 have hP:0<h:=by grind
 have h1:=tangent (1+theta) (by grind)
 have h2:=tangent (1-theta) (by grind)
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h1 (OrderedRing.mul_nonneg (show 0≤h by grind) (show 0≤1+theta by grind))
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h2 (OrderedRing.mul_nonneg (show 0≤h by grind) (show 0≤1-theta by grind))
 have he:h*(1+theta)*(1+theta-1)+h*(1-theta)*(1-theta-1)=theta*theta:=by grind
 have hs:h*(1+theta)*L.log (1+theta)+h*(1-theta)*L.log (1-theta)≤h*(1+theta)*(1+theta-1)+h*(1-theta)*(1-theta-1):=by grind
 rwa[he] at hs
structure Atom (K:Type) where
 q:K
 p:K
def qMass:List (Atom K)→K
 | []=>0
 | a::l=>a.q+qMass l
def pMass:List (Atom K)→K
 | []=>0
 | a::l=>a.p+pMass l
def entropy (L:LogData K):List (Atom K)→K
 | []=>0
 | a::l=>a.q*(L.log a.q-L.log a.p)+entropy L l
theorem entropy_nonneg (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (l:List (Atom K))(h:∀a∈l,0<a.q∧0<a.p):
 qMass l-pMass l≤entropy L l:=by
 induction l with
 | nil=>simp[qMass,pMass,entropy];grind
 | cons a l ih=>
   have ha:=h a (by simp)
   have h1:=entropy_term L tangent a.q a.p ha.1 ha.2
   have h2:=ih (by intro b hb;exact h b (by simp[hb]))
   simp only[qMass,pMass,entropy]
   grind
theorem binary_entropy (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (q h:K)(hq:0<q)(hu:q<1)(hh:2*h=1):
 q*L.log q+(1-q)*L.log (1-q)≥ -L.log 2:=by
 have hp:0<h:=by grind
 have h1:=entropy_term L tangent q h hq hp
 have h2:=entropy_term L tangent (1-q) h (by grind) hp
 have h3:=L.mul 2 h (by grind) hp
 rw[hh,log_one] at h3
 grind
theorem binary_transfer (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (q p h D R:K)(hq:0<q)(hu:q<1)(hm:1≤2*q)(hp:0<p)(hpu:p<1)(hh:2*h=1)
 (hR:0≤R)(hD:D=q*(L.log q-L.log p)+(1-q)*(L.log (1-q)-L.log (1-p))+R):
 -L.log p≤2*(D+L.log 2):=by
 have h1:=binary_entropy L tangent q h hq hu hh
 have h2:=L.mono (1-p) 1 (by grind) (by grind)
 rw[log_one] at h2
 have h3:=OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0≤1-q by grind) h2
 have h4:=L.mono p 1 hp (by grind)
 rw[log_one] at h4
 have h5:=OrderedRing.mul_le_mul_of_nonneg_right hm (show 0≤ -L.log p by grind)
 grind
def scale (a:Atom K)(l:List (Atom K)):List (Atom K):=l.map (fun b=>⟨a.q*b.q,a.p*b.p⟩)
theorem scale_qMass (a:Atom K)(l:List (Atom K)):qMass (scale a l)=a.q*qMass l:=by
 induction l with
 | nil=>simp[scale,qMass];grind
 | cons b l ih=>simp only[scale,List.map_cons,qMass] at *;grind
theorem scale_pMass (a:Atom K)(l:List (Atom K)):pMass (scale a l)=a.p*pMass l:=by
 induction l with
 | nil=>simp[scale,pMass];grind
 | cons b l ih=>simp only[scale,List.map_cons,pMass] at *;grind
theorem scale_entropy (L:LogData K)(a:Atom K)(l:List (Atom K))(ha:0<a.q∧0<a.p)
 (hl:∀b∈l,0<b.q∧0<b.p):
 entropy L (scale a l)=a.q*(L.log a.q-L.log a.p)*qMass l+a.q*entropy L l:=by
 induction l with
 | nil=>simp[scale,entropy,qMass];grind
 | cons b l ih=>
   have hb:=hl b (by simp)
   have h1:=ih (by intro c hc;exact hl c (by simp[hc]))
   simp only[scale,List.map_cons,entropy,qMass] at *
   rw[L.mul _ _ ha.1 hb.1,L.mul _ _ ha.2 hb.2,h1]
   grind
theorem entropy_append (L:LogData K)(l m:List (Atom K)):
 entropy L (l++m)=entropy L l+entropy L m:=by
 induction l with
 | nil=>simp[entropy];grind
 | cons a l ih=>simp only[List.cons_append,entropy,ih];grind
def tensor (l m:List (Atom K)):List (Atom K):=
 match l with
 | []=>[]
 | a::l=>scale a m++tensor l m
theorem tensor_entropy (L:LogData K)(l m:List (Atom K))
 (hl:∀a∈l,0<a.q∧0<a.p)(hm:∀a∈m,0<a.q∧0<a.p):
 entropy L (tensor l m)=entropy L l*qMass m+qMass l*entropy L m:=by
 induction l with
 | nil=>simp[tensor,entropy,qMass];grind
 | cons a l ih=>
   have ha:=hl a (by simp)
   have h1:=ih (by intro b hb;exact hl b (by simp[hb]))
   simp only[tensor,entropy_append,scale_entropy L a m ha hm,entropy,qMass,h1]
   grind
theorem product_entropy (L:LogData K)(l m:List (Atom K))
 (hl:∀a∈l,0<a.q∧0<a.p)(hm:∀a∈m,0<a.q∧0<a.p)
 (hql:qMass l=1)(hqm:qMass m=1):
 entropy L (tensor l m)=entropy L l+entropy L m:=by
 rw[tensor_entropy L l m hl hm,hql,hqm]
 grind
def normalize (l:List (Atom K)):List (Atom K):=scale ⟨(qMass l)⁻¹,(pMass l)⁻¹⟩ l
theorem normalized_entropy_lower (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (l:List (Atom K))(hl:∀a∈l,0<a.q∧0<a.p)
 (hq:0<qMass l)(hp:0<pMass l):
 qMass l*(L.log (qMass l)-L.log (pMass l))≤entropy L l:=by
 have hiq:=inv_pos (qMass l) hq
 have hip:=inv_pos (pMass l) hp
 have hQ:=Field.inv_mul_cancel (show qMass l≠0 by grind)
 have hP:=Field.inv_mul_cancel (show pMass l≠0 by grind)
 have hNq:qMass (normalize l)=1:=by unfold normalize;rw[scale_qMass];exact hQ
 have hNp:pMass (normalize l)=1:=by unfold normalize;rw[scale_pMass];exact hP
 have hPos:∀a∈normalize l,0<a.q∧0<a.p:=by
   intro a ha
   unfold normalize scale at ha
   obtain ⟨b,hb,he⟩:=List.mem_map.mp ha
   have hB:=hl b hb
   rw[←he]
   exact ⟨OrderedRing.mul_pos hiq hB.1,OrderedRing.mul_pos hip hB.2⟩
 have hEnt:=entropy_nonneg L tangent (normalize l) hPos
 rw[hNq,hNp] at hEnt
 have h1:=L.mul (qMass l)⁻¹ (qMass l) hiq hq
 rw[hQ,log_one] at h1
 have h2:=L.mul (pMass l)⁻¹ (pMass l) hip hp
 rw[hP,log_one] at h2
 have h3:entropy L (normalize l)=(qMass l)⁻¹*(L.log (qMass l)⁻¹-L.log (pMass l)⁻¹)*qMass l+(qMass l)⁻¹*entropy L l:=by
   unfold normalize
   exact scale_entropy L _ l ⟨hiq,hip⟩ hl
 rw[h3] at hEnt
 have hL1:L.log (qMass l)⁻¹= -L.log (qMass l):=by grind
 have hL2:L.log (pMass l)⁻¹= -L.log (pMass l):=by grind
 rw[hL1,hL2] at hEnt
 have heq:(qMass l)⁻¹*(-L.log (qMass l)-(-L.log (pMass l)))*qMass l+(qMass l)⁻¹*entropy L l=(qMass l)⁻¹*(entropy L l-qMass l*(L.log (qMass l)-L.log (pMass l))):=by grind
 rw[heq] at hEnt
 have he:0≤(qMass l)⁻¹*(entropy L l-qMass l*(L.log (qMass l)-L.log (pMass l))):=by grind
 by_cases hle:qMass l*(L.log (qMass l)-L.log (pMass l))≤entropy L l
 · exact hle
 · have ht:0<qMass l*(L.log (qMass l)-L.log (pMass l))-entropy L l:=by grind
   have hh:=OrderedRing.mul_pos hiq ht
   grind
theorem finite_event_transfer (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (l m:List (Atom K))(hl:∀a∈l,0<a.q∧0<a.p)(hm:∀a∈m,0<a.q∧0<a.p)
 (hql:0<qMass l)(hqm:0<qMass m)(hpl:0<pMass l)(hpm:0<pMass m)
 (hq:qMass l+qMass m=1)(hp:pMass l+pMass m=1)(hhalf:1≤2*qMass l)(h:K)(hh:2*h=1):
 -L.log (pMass l)≤2*(entropy L (l++m)+L.log 2):=by
 have h1:=normalized_entropy_lower L tangent l hl hql hpl
 have h2:=normalized_entropy_lower L tangent m hm hqm hpm
 let q:=qMass l
 let p:=pMass l
 have hq':qMass m=1-q:=by unfold q;grind
 have hp':pMass m=1-p:=by unfold p;grind
 let R:=entropy L (l++m)-q*(L.log q-L.log p)-(1-q)*(L.log (1-q)-L.log (1-p))
 have hR:0≤R:=by
   unfold R q p
   rw[entropy_append,←hq',←hp']
   grind
 exact binary_transfer L tangent q p h _ R hql (by unfold q;grind) hhalf hpl (by unfold p;grind) hh hR (by unfold R;grind)
theorem qMass_append (l m:List (Atom K)):qMass (l++m)=qMass l+qMass m:=by
 induction l with
 | nil=>simp[qMass];grind
 | cons a l ih=>simp only[List.cons_append,qMass,ih];grind
theorem pMass_append (l m:List (Atom K)):pMass (l++m)=pMass l+pMass m:=by
 induction l with
 | nil=>simp[pMass];grind
 | cons a l ih=>simp only[List.cons_append,pMass,ih];grind
theorem tensor_qMass (l m:List (Atom K)):qMass (tensor l m)=qMass l*qMass m:=by
 induction l with
 | nil=>simp[tensor,qMass];grind
 | cons a l ih=>simp only[tensor,qMass_append,scale_qMass,ih,qMass];grind
theorem tensor_pMass (l m:List (Atom K)):pMass (tensor l m)=pMass l*pMass m:=by
 induction l with
 | nil=>simp[tensor,pMass];grind
 | cons a l ih=>simp only[tensor,pMass_append,scale_pMass,ih,pMass];grind
theorem tensor_positive (l m:List (Atom K))(hl:∀a∈l,0<a.q∧0<a.p)(hm:∀a∈m,0<a.q∧0<a.p):
 ∀a∈tensor l m,0<a.q∧0<a.p:=by
 induction l with
 | nil=>simp[tensor]
 | cons a l ih=>
   intro b hb
   simp only[tensor,List.mem_append] at hb
   cases hb with
   | inl hB=>
     unfold scale at hB
     obtain ⟨c,hc,he⟩:=List.mem_map.mp hB
     rw[←he]
     exact ⟨OrderedRing.mul_pos (hl a (by simp)).1 (hm c hc).1,
     OrderedRing.mul_pos (hl a (by simp)).2 (hm c hc).2⟩
   | inr hB=>exact ih (by intro c hc;exact hl c (by simp[hc])) b hB
def bernoulli (h theta:K):List (Atom K):=[⟨h*(1+theta),h⟩,⟨h*(1-theta),h⟩]
theorem bernoulli_positive (h theta:K)(hh:2*h=1)(ht:0≤theta)(hu:theta<1):
 ∀a∈bernoulli h theta,0<a.q∧0<a.p:=by
 intro a ha
 have hp:0<h:=by grind
 simp only[bernoulli,List.mem_cons,List.mem_nil_iff,or_false] at ha
 rcases ha with he|he
 · subst a;exact ⟨OrderedRing.mul_pos hp (by grind),hp⟩
 · subst a;exact ⟨OrderedRing.mul_pos hp (by grind),hp⟩
theorem bernoulli_qMass (h theta:K)(hh:2*h=1):qMass (bernoulli h theta)=1:=by simp only[bernoulli,qMass];grind
theorem bernoulli_pMass (h theta:K)(hh:2*h=1):pMass (bernoulli h theta)=1:=by simp only[bernoulli,pMass];grind
theorem bernoulli_entropy (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (h theta:K)(hh:2*h=1)(ht:0≤theta)(hu:theta<1):
 entropy L (bernoulli h theta)≤theta*theta:=by
 have hp:0<h:=by grind
 have h1:=L.mul h (1+theta) hp (by grind)
 have h2:=L.mul h (1-theta) hp (by grind)
 have hc:=bernoulli_cost L tangent h theta hh ht hu
 simp only[bernoulli,entropy]
 rw[h1,h2]
 grind
def tiltLaw (h:K):List K→List (Atom K)
 | []=>[⟨1,1⟩]
 | theta::l=>tensor (bernoulli h theta) (tiltLaw h l)
def biasEnergy:List K→K
 | []=>0
 | theta::l=>theta*theta+biasEnergy l
theorem tilt_positive (h:K)(hh:2*h=1)(l:List K)(hl:∀x∈l,0≤x∧x<1):
 ∀a∈tiltLaw h l,0<a.q∧0<a.p:=by
 induction l with
 | nil=>intro a ha;simp[tiltLaw] at ha;subst a;grind
 | cons t l ih=>
   have ht:=hl t (by simp)
   exact tensor_positive _ _ (bernoulli_positive h t hh ht.1 ht.2) (ih (by intro x hx;exact hl x (by simp[hx])))
theorem tilt_qMass (h:K)(hh:2*h=1)(l:List K):qMass (tiltLaw h l)=1:=by
 induction l with
 | nil=>simp[tiltLaw,qMass];grind
 | cons t l ih=>simp only[tiltLaw,tensor_qMass,bernoulli_qMass h t hh,ih];grind
theorem tilt_pMass (h:K)(hh:2*h=1)(l:List K):pMass (tiltLaw h l)=1:=by
 induction l with
 | nil=>simp[tiltLaw,pMass];grind
 | cons t l ih=>simp only[tiltLaw,tensor_pMass,bernoulli_pMass h t hh,ih];grind
theorem tilt_entropy (L:LogData K)(tangent:∀a:K,0<a→L.log a≤a-1)
 (h:K)(hh:2*h=1)(l:List K)(hl:∀x∈l,0≤x∧x<1):
 entropy L (tiltLaw h l)≤biasEnergy l:=by
 induction l with
 | nil=>simp[tiltLaw,entropy,biasEnergy];grind
 | cons t l ih=>
   have ht:=hl t (by simp)
   have hl':∀x∈l,0≤x∧x<1:=by intro x hx;exact hl x (by simp[hx])
   have h1:=bernoulli_entropy L tangent h t hh ht.1 ht.2
   have h2:=ih hl'
   simp only[tiltLaw,biasEnergy]
   rw[product_entropy L _ _ (bernoulli_positive h t hh ht.1 ht.2) (tilt_positive h hh l hl') (bernoulli_qMass h t hh) (tilt_qMass h hh l)]
   grind
end HomogenizationEntropy
#print axioms HomogenizationEntropy.tilt_entropy
#print axioms HomogenizationEntropy.product_entropy
#print axioms HomogenizationEntropy.finite_event_transfer
#print axioms HomogenizationEntropy.bernoulli_cost
#print axioms HomogenizationEntropy.entropy_nonneg
#print axioms HomogenizationEntropy.binary_transfer

