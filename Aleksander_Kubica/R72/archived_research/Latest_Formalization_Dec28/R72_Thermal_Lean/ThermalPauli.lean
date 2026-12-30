import Std
namespace ThermalPauli
set_option autoImplicit false
structure Pauli (n:Nat) where
 x : Fin n→Bool
 z : Fin n→Bool
def mul {n:Nat}(p q:Pauli n):Pauli n:=
 ⟨fun i=>p.x i ^^ q.x i,fun i=>p.z i ^^ q.z i⟩
def active {n:Nat}(p:Pauli n)(i:Fin n):Bool:=p.x i || p.z i
def restrict {n:Nat}(p:Pauli n)(m:Fin n→Bool):Pauli n:=
 ⟨fun i=>p.x i && m i,fun i=>p.z i && m i⟩
def weight {n:Nat}(p:Pauli n):Nat:=(List.finRange n).countP (active p)
def localComm {n:Nat}(p q:Pauli n)(i:Fin n):Bool:=
 (p.x i && q.z i) ^^ (p.z i && q.x i)
def sympOn {n:Nat}(p q:Pauli n):List (Fin n)→Bool
 | []=>false
 | i::r=>localComm p q i ^^ sympOn p q r
def symp {n:Nat}(p q:Pauli n):Bool:=sympOn p q (List.finRange n)
def centralizes {n:Nat}(checks:List (Pauli n))(p:Pauli n):Prop:=
 ∀q,q∈checks→symp p q=false
theorem pauli_ext {n:Nat}(p q:Pauli n)(hx:∀i,p.x i=q.x i)(hz:∀i,p.z i=q.z i):p=q:=by
 cases p with
 |mk px pz=>
   cases q with
   |mk qx qz=>
     have he1:px=qx:=funext hx
     have he2:pz=qz:=funext hz
     subst qx
     subst qz
     rfl
theorem active_restrict {n:Nat}(p:Pauli n)(m:Fin n→Bool)(i:Fin n):
 active (restrict p m) i=(active p i && m i):=by
 change ((p.x i && m i)||(p.z i && m i))=((p.x i||p.z i)&&m i)
 cases p.x i <;> cases p.z i <;> cases m i <;> rfl
theorem restrict_partition {n:Nat}(p:Pauli n)(m:Fin n→Bool):
 mul (restrict p m) (restrict p (fun i=> !(m i)))=p:=by
 apply pauli_ext
 · intro i;change ((p.x i&&m i)^^(p.x i&& !(m i)))=p.x i
   cases p.x i <;> cases m i <;> rfl
 · intro i;change ((p.z i&&m i)^^(p.z i&& !(m i)))=p.z i
   cases p.z i <;> cases m i <;> rfl
theorem restrict_xor {n:Nat}(p:Pauli n)(m k:Fin n→Bool):
 mul (restrict p m) (restrict p k)=restrict p (fun i=>m i ^^ k i):=by
 apply pauli_ext
 · intro i;change ((p.x i&&m i)^^(p.x i&&k i))=(p.x i&&(m i^^k i))
   cases p.x i <;> cases m i <;> cases k i <;> rfl
 · intro i;change ((p.z i&&m i)^^(p.z i&&k i))=(p.z i&&(m i^^k i))
   cases p.z i <;> cases m i <;> cases k i <;> rfl
theorem local_mul {n:Nat}(p q r:Pauli n)(i:Fin n):
 localComm (mul p q) r i=(localComm p r i ^^ localComm q r i):=by
 change ((((p.x i^^q.x i)&&r.z i) ^^ ((p.z i^^q.z i)&&r.x i)))=(((p.x i&&r.z i)^^(p.z i&&r.x i)) ^^ ((q.x i&&r.z i)^^(q.z i&&r.x i)))
 cases p.x i <;> cases p.z i <;> cases q.x i <;> cases q.z i <;>
   cases r.x i <;> cases r.z i <;> rfl
theorem sympOn_mul {n:Nat}(p q r:Pauli n)(w:List (Fin n)):
 sympOn (mul p q) r w=(sympOn p r w ^^ sympOn q r w):=by
 induction w with
 |nil=>rfl
 |cons i w ih=>
   simp only[sympOn,local_mul,ih]
   cases localComm p r i <;> cases localComm q r i <;>
    cases sympOn p r w <;> cases sympOn q r w <;> rfl
theorem symp_mul {n:Nat}(p q r:Pauli n):
 symp (mul p q) r=(symp p r ^^ symp q r):=sympOn_mul p q r _
theorem centralizes_mul {n:Nat}(checks:List (Pauli n))(p q:Pauli n)
 (hp:centralizes checks p)(hq:centralizes checks q):centralizes checks (mul p q):=by
 intro r hr
 rw[symp_mul,hp _ hr,hq _ hr]
 rfl
theorem centralizes_partition {n:Nat}(checks:List (Pauli n))(p:Pauli n)(m:Fin n→Bool)
 (hp:centralizes checks p)(hm:centralizes checks (restrict p m)):
 centralizes checks (restrict p (fun i=> !(m i))):=by
 intro r hr
 have he:=congrArg (fun q=>symp q r) (restrict_partition p m)
 rw[symp_mul,hm _ hr,hp _ hr] at he
 simpa using he
theorem count_partition {n:Nat}(p:Pauli n)(m:Fin n→Bool)(w:List (Fin n)):
 w.countP (active (restrict p m))+w.countP (active (restrict p (fun i=> !(m i))))=w.countP (active p):=by
 induction w with
 |nil=>rfl
 |cons i r ih=>
   simp only[List.countP_cons,active_restrict]
   cases h:active p i <;> cases hm:m i <;> simp_all <;> omega
theorem weight_partition {n:Nat}(p:Pauli n)(m:Fin n→Bool):
 weight (restrict p m)+weight (restrict p (fun i=> !(m i)))=weight p:=count_partition p m _
theorem positive_restriction {n:Nat}(p:Pauli n)(m:Fin n→Bool)(i:Fin n)
 (ha:active p i=true)(hm:m i=true):0<weight (restrict p m):=by
 unfold weight
 apply List.countP_pos_iff.mpr
 exact ⟨i,List.mem_finRange i,by rw[active_restrict,ha,hm];rfl⟩
theorem minimum_logical_circuit {n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (m:Fin n→Bool)
 (hOn:∃i,active L i=true∧m i=true)
 (hOff:∃i,active L i=true∧m i=false):
 ¬centralizes checks (restrict L m):=by
 intro hm
 let p:=restrict L m
 let q:=restrict L (fun i=> !(m i))
 have hQ:centralizes checks q:=centralizes_partition checks L m hL hm
 obtain ⟨i,hi,him⟩:=hOn
 obtain ⟨j,hj,hjm⟩:=hOff
 have hp0:0<weight p:=positive_restriction L m i hi him
 have hq0:0<weight q:=positive_restriction L (fun i=> !(m i)) j hj (by simp[hjm])
 have hs:=weight_partition L m
 change weight p+weight q=weight L at hs
 have hp:weight p<weight L:=by omega
 have hq:weight q<weight L:=by omega
 by_cases hP:S p
 · have hQn:¬S q:=by
     intro hQ'
     have h:=hS p q hP hQ'
     change S (mul (restrict L m) (restrict L (fun i=>!(m i)))) at h
     rw[restrict_partition] at h
     exact hN h
   exact (Nat.not_le_of_gt hq) (hmin q hQ hQn)
 · exact (Nat.not_le_of_gt hp) (hmin p hm hP)
theorem equal_syndrome_same_or_complement {n:Nat}(checks:List (Pauli n))(S:Pauli n→Prop)
 (L:Pauli n)(hL:centralizes checks L)(hN:¬S L)
 (hS:∀p q,S p→S q→S (mul p q))
 (hmin:∀p,centralizes checks p→¬S p→weight L≤weight p)
 (m k:Fin n→Bool)(he:∀c,c∈checks→symp (restrict L m) c=symp (restrict L k) c):
 (∀i,active L i=true→m i=k i)∨(∀i,active L i=true→m i≠k i):=by
 classical
 let d:=fun i=>m i ^^ k i
 have hd:centralizes checks (restrict L d):=by
   intro c hc
   rw[←restrict_xor L m k,symp_mul,he c hc,Bool.xor_self]
 by_cases h0:∀i,active L i=true→m i=k i
 · exact Or.inl h0
 · right
   intro i ha hEq
   have hon:∃j,active L j=true∧d j=true:=by
     by_cases hn:∃j,active L j=true∧d j=true
     · exact hn
     · exfalso
       apply h0
       intro j hj
       by_cases h:m j=k j
       · exact h
       · exfalso; apply hn
         exact ⟨j,hj,by unfold d;cases hm:m j <;> cases hk:k j <;> simp_all⟩
   have hoff:∃j,active L j=true∧d j=false:=⟨i,ha,by unfold d;rw[hEq,Bool.xor_self]⟩
   exact (minimum_logical_circuit checks S L hL hN hS hmin d hon hoff) hd
end ThermalPauli
#print axioms ThermalPauli.minimum_logical_circuit
#print axioms ThermalPauli.equal_syndrome_same_or_complement
#print axioms ThermalPauli.symp_mul
