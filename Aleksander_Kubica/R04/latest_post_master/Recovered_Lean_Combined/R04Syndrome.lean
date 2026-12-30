import R04Multiblock
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04Syndrome
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04Multiblock
def sameSyndrome {n:Nat}(G:Label n→Prop)(x y:Label n):Prop:=
 ∀g,G g→pairing g x=pairing g y
theorem sameSyndrome_add {n:Nat}(G:Label n→Prop)(x y:Label n):
 sameSyndrome G x y ↔ ∀g,G g→pairing g (add x y)=false:=by
 constructor
 · intro h g hg
   rw[pairing_symm,pairing_add_left,pairing_symm x g,pairing_symm y g,h g hg]
   cases pairing g y <;> rfl
 · intro h g hg
   have he:=h g hg
   rw[pairing_symm,pairing_add_left,pairing_symm x g,pairing_symm y g] at he
   cases hx:pairing g x <;> cases hy:pairing g y <;> simp_all
theorem syndrome_fiber {n:Nat}(G:Label n→Prop)(E:Mask n)(x y:Label n)(hx:Supported E x):
 (Supported E y ∧ sameSyndrome G x y) ↔ Coset (annihilator G E) x y:=by
 constructor
 · rintro ⟨hy,hsy⟩
   refine ⟨add y x,⟨supported_add E y x hy hx,?_⟩,?_⟩
   · intro g hg
     have h:pairing g (add x y)=false:=(sameSyndrome_add G x y).mp hsy g hg
     rwa[add_comm] at h
   · rw[add_cancel]
 · rintro ⟨k,hk,rfl⟩
   refine ⟨supported_add E k x hk.1 hx,(sameSyndrome_add G x (add k x)).mpr ?_⟩
   intro g hg
   rw[add_comm x (add k x),add_cancel]
   exact hk.2 g hg
theorem syndrome_fiber_count {n:Nat}(G:Label n→Prop)(E:Mask n)(x:Label n)(hx:Supported E x):
 card (fun y=>Supported E y∧sameSyndrome G x y)=2^rank (annihilator G E):=by
 rw[card_eq _ _ (fun y=>syndrome_fiber G E x y hx),coset_cardinality,card_eq_pow_rank _ (annihilator_subspace G E)]
def cosetEq {n:Nat}(S:Label n→Prop)(x y:Label n):Prop:=S (add x y)
theorem coset_eq_set {n:Nat}(S:Label n→Prop)(hS:Subspace S)(x y:Label n):
 cosetEq S x y→Coset S x=Coset S y:=by
 intro h
 funext z
 apply propext
 constructor
 · rintro ⟨k,hk,rfl⟩
   refine ⟨add k (add x y),hS.2 k _ hk h,?_⟩
   rw[add_assoc k (add x y) y,add_cancel]
 · rintro ⟨k,hk,rfl⟩
   have hh:cosetEq S y x:=by unfold cosetEq at *;rwa[add_comm]
   refine ⟨add k (add y x),hS.2 k _ hk hh,?_⟩
   rw[add_assoc k (add y x) x,add_cancel]
noncomputable def representative {n:Nat}(S:Label n→Prop)(x:Label n):Label n:=
 (elems (Coset S x)).headD zero
theorem representative_mem {n:Nat}(S:Label n→Prop)(hS:Subspace S)(x:Label n):
 Coset S x (representative S x):=by
 have hx: x∈elems (Coset S x):=(mem_elems _ _).mpr ⟨zero,hS.1,(zero_add x).symm⟩
 unfold representative
 apply (mem_elems _ _).mp
 cases he:elems (Coset S x) with
 |nil=>rw[he] at hx;contradiction
 |cons a l=>simp
theorem representative_eq_iff {n:Nat}(S:Label n→Prop)(hS:Subspace S)(x y:Label n):
 representative S x=representative S y ↔ cosetEq S x y:=by
 constructor
 · intro h
   obtain ⟨a,ha,he⟩:=representative_mem S hS x
   obtain ⟨b,hb,hf⟩:=representative_mem S hS y
   rw[he,hf] at h
   have hh:=hS.2 a b ha hb
   have hEq:add a b=add x y:=by
     have h1:=congrArg (fun z=>add a z) h
     rw[←add_assoc,add_self,zero_add] at h1
     have h2:=congrArg (fun z=>add z y) h1
     rw[←add_assoc a b y, add_cancel] at h2
     exact h2.symm
   change S (add x y)
   exact hEq ▸ hh
 · intro h
   unfold representative
   rw[coset_eq_set S hS x y h]
theorem representative_idem {n:Nat}(S:Label n→Prop)(hS:Subspace S)(x:Label n):
 representative S (representative S x)=representative S x:=by
 apply (representative_eq_iff S hS _ _).mpr
 obtain ⟨a,ha,he⟩:=representative_mem S hS x
 unfold cosetEq
 rw[he,add_cancel]
 exact ha
def Representatives {n:Nat}(S K:Label n→Prop)(x:Label n):Prop:=K x∧representative S x=x
theorem representative_in_space {n:Nat}(S K:Label n→Prop)(hS:Subspace S)(hK:Subspace K)
 (hSK:∀x,S x→K x)(x:Label n)(hx:K x):Representatives S K (representative S x):=by
 refine ⟨?_,representative_idem S hS x⟩
 obtain ⟨a,ha,he⟩:=representative_mem S hS x
 rw[he]
 exact hK.2 _ _ (hSK _ ha) hx
theorem representative_partition {n:Nat}(S K:Label n→Prop)(hS:Subspace S)(hK:Subspace K)
 (hSK:∀x,S x→K x):
 card (Representatives S K)*card S=card K:=by
 apply product_to_label_card _ _ _ (fun p=>add p.2 p.1)
 · rintro ⟨a,k⟩ ⟨b,l⟩ ha hk hb hl he
   change Representatives S K a at ha
   change Representatives S K b at hb
   change add k a=add l b at he
   have hkl:S (add k l):=hS.2 _ _ hk hl
   have hab:add a b=add k l:=by
     calc
       add a b=add k (add (add k a) b):=by rw[←add_assoc k (add k a) b,←add_assoc k k a,add_self,zero_add]
       _=add k (add (add l b) b):=by rw[he]
       _=add k l:=by rw[add_cancel]
   have hcos:cosetEq S a b:=by unfold cosetEq;rw[hab];exact hkl
   have hr:= (representative_eq_iff S hS a b).mpr hcos
   rw[ha.2,hb.2] at hr
   subst b
   have hk':k=l:=by
     have hh:=congrArg (fun z=>add z a) he
     simpa only[add_cancel] using hh
   subst l
   rfl
 · intro x
   constructor
   · intro hx
     let a:=representative S x
     obtain ⟨k,hk,he⟩:=representative_mem S hS x
     refine ⟨a,k,representative_in_space S K hS hK hSK x hx,hk,?_⟩
     change add k (representative S x)=x
     rw[he,←add_assoc,add_self,zero_add]
   · rintro ⟨a,k,ha,hk,rfl⟩
     exact hK.2 _ _ (hSK _ hk) ha.1
#print axioms sameSyndrome_add
#print axioms syndrome_fiber
#print axioms syndrome_fiber_count
#print axioms coset_eq_set
#print axioms representative_mem
#print axioms representative_eq_iff
#print axioms representative_idem
#print axioms representative_in_space
#print axioms representative_partition
end R04Syndrome
