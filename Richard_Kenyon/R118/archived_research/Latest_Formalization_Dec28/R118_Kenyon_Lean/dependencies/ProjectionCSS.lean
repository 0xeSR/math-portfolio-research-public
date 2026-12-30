
import SymplecticSpan
namespace R04CSS
open SyncPauli
abbrev Mask (n:Nat):=Fin n→Bool
def unionMask {n:Nat}(A B:Mask n):Mask n:=fun i=>A i || B i
def interMask {n:Nat}(A B:Mask n):Mask n:=fun i=>A i && B i
def Disjoint {n:Nat}(A B:Mask n):Prop:=∀i,A i=true→B i=false
def Submask {n:Nat}(S A:Mask n):Prop:=∀i,S i=true→A i=true
def restrict {n:Nat}(A:Mask n)(u:Label n):Label n:=(fun i=>A i && u.1 i,fun i=>A i && u.2 i)
def Supported {n:Nat}(A:Mask n)(u:Label n):Prop:=∀i,A i=false→u.1 i=false∧u.2 i=false
def Subspace {n:Nat}(L:Label n→Prop):Prop:=L zero∧∀x y,L x→L y→L (add x y)
def Isotropic {n:Nat}(L:Label n→Prop):Prop:=∀x y,L x→L y→pairing x y=false
def On {n:Nat}(L:Label n→Prop)(A:Mask n)(u:Label n):Prop:=L u∧Supported A u
def Projected {n:Nat}(L:Label n→Prop)(A F:Mask n)(u:Label n):Prop:=
 ∃x,On L (unionMask A F) x∧restrict A x=u
theorem label_ext {n:Nat}{u v:Label n}(h1:∀i,u.1 i=v.1 i)(h2:∀i,u.2 i=v.2 i):u=v:=by
 apply Prod.ext <;> funext i
 · exact h1 i
 · exact h2 i
theorem add_comm {n:Nat}(u v:Label n):add u v=add v u:=by
 apply label_ext
 · intro i;change (u.1 i != v.1 i)=(v.1 i != u.1 i);cases u.1 i <;> cases v.1 i <;> rfl
 · intro i;change (u.2 i != v.2 i)=(v.2 i != u.2 i);cases u.2 i <;> cases v.2 i <;> rfl
theorem add_assoc {n:Nat}(u v w:Label n):add (add u v) w=add u (add v w):=by
 apply label_ext
 · intro i;change ((u.1 i != v.1 i) != w.1 i)=(u.1 i != (v.1 i != w.1 i));cases u.1 i <;> cases v.1 i <;> cases w.1 i <;> rfl
 · intro i;change ((u.2 i != v.2 i) != w.2 i)=(u.2 i != (v.2 i != w.2 i));cases u.2 i <;> cases v.2 i <;> cases w.2 i <;> rfl
theorem add_zero {n:Nat}(u:Label n):add u zero=u:=by
 apply label_ext
 · intro i;change (u.1 i != false)=u.1 i;cases u.1 i <;> rfl
 · intro i;change (u.2 i != false)=u.2 i;cases u.2 i <;> rfl
theorem zero_add {n:Nat}(u:Label n):add zero u=u:=by rw[add_comm,add_zero]
theorem add_self {n:Nat}(u:Label n):add u u=zero:=by
 apply label_ext
 · intro i;change (u.1 i != u.1 i)=false;cases u.1 i <;> rfl
 · intro i;change (u.2 i != u.2 i)=false;cases u.2 i <;> rfl
theorem add_cancel {n:Nat}(u v:Label n):add (add u v) v=u:=by rw[add_assoc,add_self,add_zero]
theorem add_left_cancel {n:Nat}(u v w:Label n)(h:add u v=add u w):v=w:=by
 have he:=congrArg (fun z=>add u z) h
 rw[←add_assoc,←add_assoc,add_self,zero_add,zero_add] at he
 exact he
theorem add_eq_zero {n:Nat}(u v:Label n):add u v=zero ↔ u=v:=by
 constructor
 · intro h;have he:=congrArg (fun z=>add z v) h;rw[add_cancel,zero_add] at he;exact he
 · intro h;rw[h,add_self]
theorem restrict_add {n:Nat}(A:Mask n)(u v:Label n):restrict A (add u v)=add (restrict A u) (restrict A v):=by
 apply label_ext
 · intro i;change (A i && (u.1 i != v.1 i))=((A i && u.1 i) !=(A i && v.1 i))
   cases A i <;> cases u.1 i <;> cases v.1 i <;> rfl
 · intro i;change (A i && (u.2 i != v.2 i))=((A i && u.2 i) !=(A i && v.2 i))
   cases A i <;> cases u.2 i <;> cases v.2 i <;> rfl
theorem restrict_zero {n:Nat}(A:Mask n):restrict A zero=zero:=by
 apply label_ext <;> intro i <;> change (A i && false)=false <;> cases A i <;> rfl
theorem supported_zero {n:Nat}(A:Mask n):Supported A zero:=by intro i _;exact ⟨rfl,rfl⟩
theorem supported_add {n:Nat}(A:Mask n)(u v:Label n)(hu:Supported A u)(hv:Supported A v):Supported A (add u v):=by
 intro i hi
 obtain ⟨hu1,hu2⟩:=hu i hi
 obtain ⟨hv1,hv2⟩:=hv i hi
 constructor
 · change (u.1 i != v.1 i)=false;rw[hu1,hv1];rfl
 · change (u.2 i != v.2 i)=false;rw[hu2,hv2];rfl
theorem restrict_supported {n:Nat}(A:Mask n)(u:Label n):Supported A (restrict A u):=by
 intro i hi
 constructor
 · change (A i && u.1 i)=false;rw[hi];rfl
 · change (A i && u.2 i)=false;rw[hi];rfl
theorem restrict_fixed {n:Nat}(A:Mask n)(u:Label n)(h:Supported A u):restrict A u=u:=by
 apply label_ext
 · intro i;change (A i && u.1 i)=u.1 i
   cases hi:A i
   · rw[(h i hi).1];rfl
   · rfl
 · intro i;change (A i && u.2 i)=u.2 i
   cases hi:A i
   · rw[(h i hi).2];rfl
   · rfl
theorem restrict_overlap {n:Nat}(A B:Mask n)(u:Label n):restrict A (restrict B u)=restrict (interMask A B) u:=by
 apply label_ext <;> intro i
 · change (A i && (B i && u.1 i))=((A i && B i) && u.1 i);cases A i <;> cases B i <;> cases u.1 i <;> rfl
 · change (A i && (B i && u.2 i))=((A i && B i) && u.2 i);cases A i <;> cases B i <;> cases u.2 i <;> rfl
theorem support_mono {n:Nat}{A B:Mask n}(h:Submask A B)(u:Label n)(hu:Supported A u):Supported B u:=by
 intro i hi
 cases ha:A i
 · exact hu i ha
 · have hh:=h i ha;rw[hi] at hh;contradiction
theorem union_submask_left {n:Nat}(A B:Mask n):Submask A (unionMask A B):=by intro i hi;unfold unionMask;rw[hi];rfl
theorem union_submask_right {n:Nat}(A B:Mask n):Submask B (unionMask A B):=by intro i hi;unfold unionMask;rw[hi];cases A i <;> rfl
theorem union_submask_mono {n:Nat}(A S F:Mask n)(h:Submask S A):Submask (unionMask S F) (unionMask A F):=by
 intro i hi;unfold unionMask at hi ⊢
 cases hs:S i
 · cases hf:F i
   · rw[hs,hf] at hi;contradiction
   · cases A i <;> rfl
 · rw[h i hs];rfl
theorem on_subspace {n:Nat}(L:Label n→Prop)(A:Mask n)(h:Subspace L):Subspace (On L A):=by
 refine ⟨⟨h.1,supported_zero A⟩,?_⟩
 intro u v hu hv
 exact ⟨h.2 u v hu.1 hv.1,supported_add A u v hu.2 hv.2⟩
theorem projected_subspace {n:Nat}(L:Label n→Prop)(A F:Mask n)(h:Subspace L):Subspace (Projected L A F):=by
 refine ⟨⟨zero,⟨h.1,supported_zero _⟩,restrict_zero A⟩,?_⟩
 rintro u v ⟨x,hx,hxu⟩ ⟨y,hy,hyv⟩
 refine ⟨add x y,(on_subspace L (unionMask A F) h).2 x y hx hy,?_⟩
 rw[restrict_add,hxu,hyv]
theorem projected_supported {n:Nat}(L:Label n→Prop)(A F:Mask n)(u:Label n)(h:Projected L A F u):Supported A u:=by
 obtain ⟨x,_,hx⟩:=h
 rw[←hx];exact restrict_supported A x
theorem projected_orthogonal {n:Nat}(L:Label n→Prop)(A F G:Mask n)
 (hIso:Isotropic L)(hFG:Disjoint F G)
 (u v:Label n)(hu:Projected L A F u)(hv:Projected L A G v):pairing u v=false:=by
 obtain ⟨x,hx,hxu⟩:=hu
 obtain ⟨y,hy,hyv⟩:=hv
 have hLocal:(fun i:Fin n=>((restrict A x).1 i && (restrict A y).2 i) !=((restrict A x).2 i && (restrict A y).1 i))=
   (fun i:Fin n=>(x.1 i && y.2 i) !=(x.2 i && y.1 i)):=by
   funext i
   cases ha:A i
   · cases hf:F i
     · have hsf:unionMask A F i=false:=by unfold unionMask;rw[ha,hf];rfl
       obtain ⟨h1,h2⟩:=hx.2 i hsf
       simp [restrict,ha,h1,h2]
     · have hg:=hFG i hf
       have hsg:unionMask A G i=false:=by unfold unionMask;rw[ha,hg];rfl
       obtain ⟨h1,h2⟩:=hy.2 i hsg
       simp [restrict,ha,h1,h2]
   · simp [restrict,ha]
 rw[←hxu,←hyv]
 unfold pairing pairingOn
 rw[hLocal]
 exact hIso x y hx.1 hy.1
theorem projection_submask_image {n:Nat}(L:Label n→Prop)(A F S:Mask n)(hSA:Submask S A)(hAF:Disjoint A F)
 (u:Label n):
 (∃x,On L (unionMask S F) x∧restrict A x=u) ↔ On (Projected L A F) S u:=by
 constructor
 · rintro ⟨x,hx,hxu⟩
   refine ⟨⟨x,⟨hx.1,support_mono (union_submask_mono A S F hSA) x hx.2⟩,hxu⟩,?_⟩
   rw[←hxu]
   intro i hSi
   cases hAi:A i
   · simp [restrict,hAi]
   · have hF:F i=false:=hAF i hAi
     have hh:unionMask S F i=false:=by unfold unionMask;rw[hSi,hF];rfl
     obtain ⟨h1,h2⟩:=hx.2 i hh
     simp [restrict,h1,h2,hAi]
 · rintro ⟨⟨x,hx,hxu⟩,hu⟩
   refine ⟨x,⟨hx.1,?_⟩,hxu⟩
   intro i hSFi
   have hh:S i=false∧F i=false:=by simpa [unionMask] using hSFi
   obtain ⟨hS,hF⟩:=hh
   cases hA:A i
   · exact hx.2 i (by unfold unionMask;rw[hA,hF];rfl)
   · obtain ⟨h1,h2⟩:=hu i hS
     rw[←hxu] at h1 h2
     simp [restrict,hA] at h1 h2
     exact ⟨h1,h2⟩
#print axioms projected_orthogonal

theorem projection_kernel_eq {n:Nat}(L:Label n→Prop)(A F S:Mask n)(hSA:Submask S A)(hAF:Disjoint A F)
 (x:Label n): (On L (unionMask S F) x∧restrict A x=zero) ↔ On L F x:=by
 constructor
 · rintro ⟨hx,hzero⟩
   refine ⟨hx.1,?_⟩
   intro i hF
   cases hS:S i
   · exact hx.2 i (by unfold unionMask;rw[hS,hF];rfl)
   · have hA:=hSA i hS
     have h1:=congrArg (fun u:Label n=>u.1 i) hzero
     have h2:=congrArg (fun u:Label n=>u.2 i) hzero
     change (A i && x.1 i)=false at h1
     change (A i && x.2 i)=false at h2
     rw[hA] at h1 h2
     exact ⟨h1,h2⟩
 · intro hx
   refine ⟨⟨hx.1,support_mono (union_submask_right S F) x hx.2⟩,?_⟩
   apply label_ext
   · intro i;change (A i && x.1 i)=false
     cases hA:A i
     · rfl
     · rw[(hx.2 i (hAF i hA)).1];rfl
   · intro i;change (A i && x.2 i)=false
     cases hA:A i
     · rfl
     · rw[(hx.2 i (hAF i hA)).2];rfl
theorem projection_fiber_translation {n:Nat}(L:Label n→Prop)(A F S:Mask n)
 (hSA:Submask S A)(hAF:Disjoint A F)(hL:Subspace L)
 (x u:Label n)(hx:On L (unionMask S F) x)(hxu:restrict A x=u)(z:Label n):
 (On L (unionMask S F) z∧restrict A z=u) ↔ On L F (add z x):=by
 have hSpace:=on_subspace L (unionMask S F) hL
 constructor
 · rintro ⟨hz,hzu⟩
   apply (projection_kernel_eq L A F S hSA hAF (add z x)).mp
   refine ⟨hSpace.2 z x hz hx,?_⟩
   rw[restrict_add,hzu,hxu,add_self]
 · intro hz
   obtain ⟨h1,h2⟩:=(projection_kernel_eq L A F S hSA hAF (add z x)).mpr hz
   have hh:=hSpace.2 (add z x) x h1 hx
   rw[add_cancel] at hh
   have hProj:=congrArg (fun v=>add v u) h2
   rw[restrict_add,hxu,add_cancel,zero_add] at hProj
   exact ⟨hh,hProj⟩
theorem fiber_from_kernel {n:Nat}(L:Label n→Prop)(A F S:Mask n)
 (hSA:Submask S A)(hAF:Disjoint A F)(hL:Subspace L)
 (x u:Label n)(hx:On L (unionMask S F) x)(hxu:restrict A x=u)(k:Label n)(hk:On L F k):
 On L (unionMask S F) (add k x)∧restrict A (add k x)=u:=by
 apply (projection_fiber_translation L A F S hSA hAF hL x u hx hxu (add k x)).mpr
 rw[add_cancel];exact hk
abbrev CSSLabel (n:Nat):=Label n×Label n
def cssAdd {n:Nat}(p q:CSSLabel n):CSSLabel n:=(add p.1 q.1,add p.2 q.2)
def cssZero {n:Nat}:CSSLabel n:=(zero,zero)
def cssSupported {n:Nat}(S:Mask n)(p:CSSLabel n):Prop:=Supported S p.1∧Supported S p.2
def CSSProduct {n:Nat}(U V:Label n→Prop)(p:CSSLabel n):Prop:=U p.1∧V p.2
def cssPairing {n:Nat}(p q:CSSLabel n):Bool:=
 pairing p.1 q.2 != pairing p.2 q.1
def physicalLocalPairing {n:Nat}(p q:CSSLabel n)(i:Fin n):Bool:=
 -- x first and second packet qubits; z exponents encoded in the swapped order
 (((p.1.1 i && q.2.2 i) !=(p.2.2 i && q.1.1 i)) !=
 ((p.1.2 i && q.2.1 i) !=(p.2.1 i && q.1.2 i)))
theorem css_physical_pairing {n:Nat}(p q:CSSLabel n):
 cssPairing p q=parityOn (List.finRange n) (physicalLocalPairing p q):=by
 unfold cssPairing pairing pairingOn
 rw[←parity_xor]
 apply congrArg (parityOn (List.finRange n))
 funext i
 unfold physicalLocalPairing
 cases p.1.1 i <;> cases p.1.2 i <;> cases p.2.1 i <;> cases p.2.2 i <;>
   cases q.1.1 i <;> cases q.1.2 i <;> cases q.2.1 i <;> cases q.2.2 i <;> rfl
theorem css_product_isotropic {n:Nat}(U V:Label n→Prop)
 (hOrth:∀u v,U u→V v→pairing u v=false)
 (p q:CSSLabel n)(hp:CSSProduct U V p)(hq:CSSProduct U V q):cssPairing p q=false:=by
 unfold cssPairing
 rw[hOrth p.1 q.2 hp.1 hq.2,pairing_symm p.2 q.1,hOrth q.1 p.2 hq.1 hp.2]
 rfl
theorem css_from_disjoint_projection {n:Nat}(L:Label n→Prop)(A F G:Mask n)
 (hIso:Isotropic L)(hFG:Disjoint F G)(p q:CSSLabel n)
 (hp:CSSProduct (Projected L A F) (Projected L A G) p)
 (hq:CSSProduct (Projected L A F) (Projected L A G) q):
 parityOn (List.finRange n) (physicalLocalPairing p q)=false:=by
 rw[←css_physical_pairing]
 exact css_product_isotropic _ _ (projected_orthogonal L A F G hIso hFG) p q hp hq
#print axioms projection_submask_image
#print axioms projection_fiber_translation
#print axioms css_from_disjoint_projection
end R04CSS

