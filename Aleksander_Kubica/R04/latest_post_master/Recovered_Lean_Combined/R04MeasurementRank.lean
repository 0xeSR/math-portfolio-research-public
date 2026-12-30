import R04Syndrome
import R04PauliOperator
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R04MeasurementRank
open SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04ClassicalSecret R04PauliOperator
theorem pair_self {n:Nat}(p:Label n):pairing p p=false:=by
 unfold pairing pairingOn
 have h:(fun i:Fin n=>((p.1 i&&p.2 i)!=(p.2 i&&p.1 i)))=(fun _=>false):=by
   funext i
   cases p.1 i <;> cases p.2 i <;> rfl
 rw[h,parity_false]
theorem pair_add_right {n:Nat}(x y z:Label n):
 pairing x (add y z)=(pairing x y != pairing x z):=by
 rw[pairing_symm x (add y z),pairing_add_left,pairing_symm y x,pairing_symm z x]
def commuteKernel {n:Nat}(G:Label n→Prop)(p:Label n)(x:Label n):Prop:=G x∧pairing x p=false
def addGenerator {n:Nat}(H:Label n→Prop)(p:Label n)(x:Label n):Prop:=H x∨Coset H p x
theorem commuteKernel_space {n:Nat}(G:Label n→Prop)(hG:Subspace G)(p:Label n):Subspace (commuteKernel G p):=
 bit_kernel_subspace G hG _ (pairing_linear_bit p)
theorem addGenerator_space {n:Nat}(H:Label n→Prop)(hH:Subspace H)(p:Label n):Subspace (addGenerator H p):=by
 refine ⟨Or.inl hH.1,?_⟩
 intro x y hx hy
 rcases hx with hx|⟨a,ha,rfl⟩ <;> rcases hy with hy|⟨b,hb,rfl⟩
 · exact Or.inl (hH.2 _ _ hx hy)
 · exact Or.inr ⟨add x b,hH.2 _ _ hx hb,(add_assoc x b p).symm⟩
 · refine Or.inr ⟨add a y,hH.2 _ _ ha hy,?_⟩
   rw[add_assoc a p y,add_comm p y,←add_assoc a y p]
 · apply Or.inl
   have hEq:add (add a p) (add b p)=add a b:=by
     rw[add_assoc a p (add b p),add_comm p (add b p),add_cancel]
   rw[hEq]
   exact hH.2 _ _ ha hb
theorem addGenerator_iso {n:Nat}(H:Label n→Prop)(hIso:Isotropic H)(p:Label n)
 (hComm:∀x,H x→pairing x p=false):Isotropic (addGenerator H p):=by
 intro x y hx hy
 rcases hx with hx|⟨a,ha,rfl⟩ <;> rcases hy with hy|⟨b,hb,rfl⟩
 · exact hIso _ _ hx hy
 · rw[pair_add_right,hIso x b hx hb,hComm x hx];rfl
 · rw[pairing_add_left,hIso a y ha hy,pairing_symm p y,hComm y hy];rfl
 · rw[pairing_add_left,pair_add_right,pair_add_right,hIso a b ha hb,hComm a ha,pairing_symm p b,hComm b hb,pair_self];rfl
theorem addGenerator_rank {n:Nat}(H:Label n→Prop)(hH:Subspace H)(p:Label n)(hp:¬H p):
 rank (addGenerator H p)=rank H+1:=by
 have hc:=card_disjoint_union H (Coset H p) (fun x hx hy=>coset_disjoint_if_nonmember H hH p hp x hy hx)
 change card (addGenerator H p)=card H+card (Coset H p) at hc
 rw[coset_cardinality,card_eq_pow_rank H hH] at hc
 unfold rank
 rw[hc]
 have he:2^rank H+2^rank H=2^(rank H+1):=by rw[Nat.pow_succ];omega
 rw[he,Nat.log2_two_pow]
 rfl
theorem maximal_isotropic_eq_orth {n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(hR:rank G=n)(p:Label n):
 orth G p↔G p:=by
 have hSub:∀x,G x→orth G x:=fun x hx=>⟨full_support x,fun y hy=>hIso y x hy hx⟩
 constructor
 · intro hp
   by_cases h:G p
   · exact h
   · have hStrict:=rank_strict_of_proper G (orth G) hG (orth_subspace G) hSub p hp h
     have hOrth:=orth_rank G hG
     omega
 · exact hSub p
theorem measurement_rank_closure {n:Nat}(G:Label n→Prop)(hG:Subspace G)(hIso:Isotropic G)(hR:rank G=n)
 (p:Label n)(hp:¬G p):
 let H:=commuteKernel G p
 let K:=addGenerator H p
 Subspace K∧Isotropic K∧rank K=n∧K p∧(∀x,H x→K x):=by
 classical
 let H:=commuteKernel G p
 let K:=addGenerator H p
 have hNot:¬orth G p:=fun h=>hp ((maximal_isotropic_eq_orth G hG hIso hR p).mp h)
 have hAnti:∃g,G g∧pairing g p=true:=by
   by_cases he:∃g,G g∧pairing g p=true
   · exact he
   · exfalso
     apply hNot
     refine ⟨full_support p,?_⟩
     intro g hg
     cases h:pairing g p
     · rfl
     · exact False.elim (he ⟨g,hg,h⟩)
 obtain ⟨g,hg,hPair⟩:=hAnti
 have hH:=commuteKernel_space G hG p
 have hK:=addGenerator_space H hH p
 have hKIso:=addGenerator_iso H (fun x y hx hy=>hIso x y hx.1 hy.1) p (fun x hx=>hx.2)
 have hpH:¬H p:=fun h=>hp h.1
 have hrH:=rank_bit_kernel G hG _ (pairing_linear_bit p) g hg hPair
 change rank G=rank H+1 at hrH
 have hrK:=addGenerator_rank H hH p hpH
 refine ⟨hK,hKIso,by change rank K=n; change rank K=rank H+1 at hrK; omega,Or.inr ⟨zero,hH.1,(zero_add p).symm⟩,?_⟩
 intro x hx;exact Or.inl hx
#print axioms pair_self
#print axioms pair_add_right
#print axioms commuteKernel_space
#print axioms addGenerator_space
#print axioms addGenerator_iso
#print axioms addGenerator_rank
#print axioms maximal_isotropic_eq_orth
#print axioms measurement_rank_closure
end R04MeasurementRank
