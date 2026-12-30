
import R04Multiblock
namespace R04PauliOperator
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank
set_option maxHeartbeats 2000000
def zvec {n:Nat}:Vec n:=fun _=>false
def vRestrict {n:Nat}(S:Mask n)(u:Vec n):Vec n:=fun i=>S i&&u i
theorem vxor_comm {n:Nat}(x y:Vec n):vxor x y=vxor y x:=by funext i;unfold vxor;cases x i <;> cases y i <;> rfl
theorem vxor_assoc {n:Nat}(x y z:Vec n):vxor (vxor x y) z=vxor x (vxor y z):=by funext i;unfold vxor;cases x i <;> cases y i <;> cases z i <;> rfl
theorem vxor_zero {n:Nat}(x:Vec n):vxor x zvec=x:=by funext i;unfold vxor zvec;cases x i <;> rfl
theorem vxor_self {n:Nat}(x:Vec n):vxor x x=zvec:=by funext i;unfold vxor zvec;cases x i <;> rfl
theorem vxor_cancel {n:Nat}(x y:Vec n):vxor (vxor x y) y=x:=by rw[vxor_assoc,vxor_self,vxor_zero]
theorem vxor_eq_left_zero {n:Nat}(x y:Vec n)(h:vxor x y=y):x=zvec:=by
 have hh:=congrArg (fun z=>vxor z y) h
 rwa[vxor_cancel,vxor_self] at hh
theorem vxor_eq_shift {n:Nat}(x y z:Vec n):x=vxor z y↔y=vxor z x:=by
 constructor <;> intro h
 · rw[h,vxor_comm z (vxor z y),vxor_comm z y,vxor_cancel]
 · rw[h,vxor_comm z (vxor z x),vxor_comm z x,vxor_cancel]
theorem vxor_supported {n:Nat}(S:Mask n)(x y:Vec n)(hx:supportedVec S x)(hy:supportedVec S y):supportedVec S (vxor x y):=by
 intro i hi
 unfold vxor;rw[hx i hi,hy i hi];rfl
theorem support_xor_right {n:Nat}(S:Mask n)(x y:Vec n)(hy:supportedVec S y)(h:supportedVec S (vxor x y)):supportedVec S x:=by
 have hh:=vxor_supported S (vxor x y) y h hy
 rwa[vxor_cancel] at hh
theorem vRestrict_supported {n:Nat}(S:Mask n)(x:Vec n):supportedVec S (vRestrict S x):=by intro i hi;unfold vRestrict;rw[hi];rfl
theorem vRestrict_fixed {n:Nat}(S:Mask n)(x:Vec n)(h:supportedVec S x):vRestrict S x=x:=by
 funext i;unfold vRestrict
 cases hs:S i
 · rw[h i hs];rfl
 · rfl
def dotBit {n:Nat}(u v:Vec n):Bool:=parityOn (List.finRange n) (fun i=>u i&&v i)
theorem dotBit_symm {n:Nat}(u v:Vec n):dotBit u v=dotBit v u:=by
 unfold dotBit
 apply congrArg (parityOn (List.finRange n))
 funext i;cases u i <;> cases v i <;> rfl
theorem dotBit_add_left {n:Nat}(u v w:Vec n):dotBit (vxor u v) w=(dotBit u w != dotBit v w):=by
 unfold dotBit
 rw[←parity_xor]
 apply congrArg (parityOn (List.finRange n))
 funext i;unfold vxor;cases u i <;> cases v i <;> cases w i <;> rfl
theorem dotBit_add_right {n:Nat}(u v w:Vec n):dotBit u (vxor v w)=(dotBit u v != dotBit u w):=by
 rw[dotBit_symm u (vxor v w),dotBit_add_left,dotBit_symm v u,dotBit_symm w u]
theorem parity_false {α:Type}(l:List α):parityOn l (fun _=>false)=false:=by
 induction l with
 | nil=>rfl
 | cons i l ih=>rw[parityOn,ih];rfl
theorem dotBit_zero {n:Nat}(u:Vec n):dotBit zvec u=false:=by
 unfold dotBit
 change parityOn (List.finRange n) (fun i=>false&&u i)=false
 exact parity_false _
theorem dotBit_unit {n:Nat}(u:Vec n)(i:Fin n):dotBit u (unitVec i)=u i:=by
 unfold dotBit
 have he:(fun j=>u j&&unitVec i j)=(fun j=>if j=i then u i else false):=by
   funext j
   by_cases h:j=i
   · subst j;simp[unitVec]
   · simp[unitVec,h]
 rw[he,parity_single _ (List.nodup_finRange n) i (u i)]
 simp[List.mem_finRange]
theorem dotBit_disjoint {n:Nat}(S T:Mask n)(hST:Disjoint S T)(x y:Vec n)
 (hx:supportedVec S x)(hy:supportedVec T y):dotBit x y=false:=by
 unfold dotBit
 have he:(fun i=>x i&&y i)=(fun _=>false):=by
   funext i
   cases hS:S i
   · rw[hx i hS];rfl
   · rw[hy i (hST i hS)]
     cases x i <;> rfl
 rw[he,parity_false]
theorem unitVec_supported {n:Nat}(S:Mask n)(i:Fin n)(hi:S i=true):supportedVec S (unitVec i):=by
 intro j hj
 have he:j≠i:=by intro h;subst j;rw[hi] at hj;contradiction
 simp[unitVec,he]
theorem supportedVec_translate_perm {n:Nat}(S:Mask n)(v:Vec n)(hv:supportedVec S v):
 ((listSupportedVec S).map (fun x=>vxor x v)).Perm (listSupportedVec S):=by
 apply (List.perm_ext_iff_of_nodup (nodup_map_of_injective _ _ (listSupportedVec_nodup S) (fun a b _ _ h=>by
   have hh:=congrArg (fun z=>vxor z v) h;rw[vxor_cancel,vxor_cancel] at hh;exact hh)) (listSupportedVec_nodup S)).mpr
 intro x;rw[List.mem_map,listSupportedVec_mem]
 constructor
 · rintro ⟨y,hy,rfl⟩;exact vxor_supported S y v ((listSupportedVec_mem S y).mp hy) hv
 · intro hx;exact ⟨vxor x v,(listSupportedVec_mem S _).mpr (vxor_supported S x v hx hv),vxor_cancel x v⟩
section Field
variable {F:Type} [Field F]
local instance : NatCast F:=Semiring.natCast
def sumOn {α:Type}(l:List α)(f:α→F):F:=
 match l with | []=>0 | x::xs=>f x+sumOn xs f
theorem sumOn_congr {α:Type}(l:List α)(f g:α→F)(h:∀x,x∈l→f x=g x):sumOn l f=sumOn l g:=by
 induction l with
 | nil=>rfl
 | cons a xs ih=>rw[sumOn,sumOn,h a (by simp),ih (fun x hx=>h x (List.mem_cons.mpr (Or.inr hx)))]
theorem sumOn_add {α:Type}(l:List α)(f g:α→F):sumOn l (fun x=>f x+g x)=sumOn l f+sumOn l g:=by
 induction l with
 | nil=>simp[sumOn];grind
 | cons a xs ih=>rw[sumOn,sumOn,sumOn,ih];grind
theorem sumOn_neg {α:Type}(l:List α)(f:α→F):sumOn l (fun x=> -(f x))= -(sumOn l f):=by
 induction l with
 | nil=>simp[sumOn];grind
 | cons a xs ih=>rw[sumOn,sumOn,ih];grind
theorem sumOn_mul_left {α:Type}(l:List α)(c:F)(f:α→F):sumOn l (fun x=>c*f x)=c*sumOn l f:=by
 induction l with
 | nil=>simp[sumOn];grind
 | cons a xs ih=>rw[sumOn,sumOn,ih];grind
theorem sumOn_mul_right {α:Type}(l:List α)(c:F)(f:α→F):sumOn l (fun x=>f x*c)=sumOn l f*c:=by
 have he:(fun x=>f x*c)=(fun x=>c*f x):=by funext x;grind
 rw[he,sumOn_mul_left];grind
theorem sumOn_zero {α:Type}(l:List α):sumOn l (fun _=>(0:F))=0:=by
 induction l with
 | nil=>rfl
 | cons a xs ih=>rw[sumOn,ih];grind
theorem sumOn_const {α:Type}(l:List α)(c:F):sumOn l (fun _=>c)=(l.length:F)*c:=by
 induction l with
 | nil=>simp[sumOn];grind
 | cons a xs ih=>rw[sumOn,ih,List.length_cons];grind
theorem sumOn_map {α β:Type}(l:List α)(g:α→β)(f:β→F):sumOn (l.map g) f=sumOn l (f∘g):=by
 induction l with
 | nil=>rfl
 | cons a xs ih=>rw[List.map_cons,sumOn,sumOn,ih];rfl
theorem sumOn_perm {α:Type}(l m:List α)(h:l.Perm m)(f:α→F):sumOn l f=sumOn m f:=by
 induction h with
 | nil=>rfl
 | cons x _ ih=>rw[sumOn,sumOn,ih]
 | swap a b l=>simp only[sumOn];grind
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem sumOn_swap {α β:Type}(l:List α)(m:List β)(f:α→β→F):
 sumOn l (fun a=>sumOn m (f a))=sumOn m (fun b=>sumOn l (fun a=>f a b)):=by
 induction l with
 | nil=>rw[sumOn];symm;exact sumOn_zero m
 | cons a xs ih=>
   rw[sumOn,ih]
   change sumOn m (f a)+sumOn m (fun b=>sumOn xs (fun z=>f z b))=
    sumOn m (fun b=>f a b+sumOn xs (fun z=>f z b))
   rw[sumOn_add]
theorem sumOn_filter {α:Type}(l:List α)(p:α→Bool)(f:α→F):
 sumOn (l.filter p) f=sumOn l (fun x=>if p x then f x else 0):=by
 induction l with
 | nil=>rfl
 | cons a xs ih=>
   rw[List.filter_cons,sumOn]
   cases h:p a
   · simp only[if_false,Bool.false_eq_true]
     rw[ih];grind
   · simp only[if_true,sumOn,ih]
theorem sumOn_delta {α:Type}[DecidableEq α](l:List α)(h:l.Nodup)(a:α)(ha:a∈l)(f:α→F):
 sumOn l (fun x=>if x=a then f x else 0)=f a:=by
 induction l with
 | nil=>simp at ha
 | cons b xs ih=>
   obtain ⟨hb,hxs⟩:=List.nodup_cons.mp h
   cases List.mem_cons.mp ha with
   | inl he=>
     subst b
     rw[sumOn,if_pos rfl]
     have hzero:sumOn xs (fun x=>if x=a then f x else 0)=0:=by
       calc
         sumOn xs (fun x=>if x=a then f x else 0)=sumOn xs (fun _=>(0:F)):=by
           apply sumOn_congr
           intro x hx
           have hxa:x≠a:=by intro h;subst x;exact hb hx
           rw[if_neg hxa]
         _=0:=sumOn_zero xs
     rw[hzero];grind
   | inr he=>
     have hba:b≠a:=by intro h;subst b;exact hb he
     rw[sumOn,if_neg hba,ih hxs he];grind
def signF (b:Bool):F:=if b then -1 else 1
theorem signF_xor (b c:Bool):signF (F:=F) (b != c)=signF b*signF c:=by cases b <;> cases c <;> unfold signF <;> grind
theorem signF_flip (b:Bool):signF (F:=F) (b != true)= -(signF b):=by cases b <;> unfold signF <;> grind
theorem pow_two_nonzero (h2:(2:F)≠0)(n:Nat):(2:F)^n≠0:=by
 induction n with
 | zero=>rw[Semiring.pow_zero];grind
 | succ n ih=>rw[Semiring.pow_succ];intro h;grind
theorem natCast_pow_two (n:Nat):((2^n:Nat):F)=(2:F)^n:=by
 induction n with
 | zero=>rw[Nat.pow_zero,Semiring.pow_zero];grind
 | succ n ih=>rw[Nat.pow_succ,Semiring.pow_succ];grind
theorem dot_sign_cancellation {n:Nat}(S:Mask n)(z:Vec n)(h2:(2:F)≠0)(i:Fin n)(hi:S i=true)(hz:z i=true):
 sumOn (listSupportedVec S) (fun x=>signF (F:=F) (dotBit z x))=0:=by
 have hp:=supportedVec_translate_perm S (unitVec i) (unitVec_supported S i hi)
 have hh:=sumOn_perm _ _ hp (fun x=>signF (F:=F) (dotBit z x))
 rw[sumOn_map] at hh
 have he:(fun x=>signF (F:=F) (dotBit z (vxor x (unitVec i))))=(fun x=> -(signF (dotBit z x))):=by
   funext x
   rw[dotBit_add_right,dotBit_unit,hz,signF_flip]
 change sumOn (listSupportedVec S) (fun x=>signF (F:=F) (dotBit z (vxor x (unitVec i))))=
   sumOn (listSupportedVec S) (fun x=>signF (F:=F) (dotBit z x)) at hh
 rw[he,sumOn_neg] at hh
 grind
def pauliAction {n:Nat}(u:Label n)(ψ:Vec n→F)(x:Vec n):F:=
 signF (dotBit u.2 (vxor x u.1))*ψ (vxor x u.1)
theorem pauliAction_mul {n:Nat}(u v:Label n)(ψ:Vec n→F)(x:Vec n):
 pauliAction u (pauliAction v ψ) x=signF (dotBit u.2 v.1)*pauliAction (add u v) ψ x:=by
 unfold pauliAction
 change signF (dotBit u.2 (vxor x u.1))* (signF (dotBit v.2 (vxor (vxor x u.1) v.1))*ψ (vxor (vxor x u.1) v.1))=
   signF (dotBit u.2 v.1)*(signF (dotBit (vxor u.2 v.2) (vxor x (vxor u.1 v.1)))*ψ (vxor x (vxor u.1 v.1)))
 rw[vxor_assoc x u.1 v.1,dotBit_add_left,signF_xor]
 have he:vxor x u.1=vxor (vxor x (vxor u.1 v.1)) v.1:=by rw[←vxor_assoc x u.1 v.1,vxor_cancel]
 rw[he,dotBit_add_right,signF_xor]
 grind
theorem pauliAction_zero {n:Nat}(ψ:Vec n→F)(x:Vec n):pauliAction zero ψ x=ψ x:=by
 unfold pauliAction
 change signF (dotBit zvec (vxor x zvec))*ψ (vxor x zvec)=ψ x
 rw[vxor_zero,dotBit_zero]
 unfold signF;grind
noncomputable def matrixEntry {n:Nat}(u:Label n)(x y:Vec n):F:=
 open Classical in if x=vxor y u.1 then signF (dotBit u.2 y) else 0
theorem pauliAction_basis {n:Nat}(u:Label n)(x y:Vec n): (open Classical in pauliAction u (fun z=>if z=y then (1:F) else 0) x=matrixEntry u x y):=by
 classical
 unfold pauliAction matrixEntry
 by_cases h:x=vxor y u.1
 · have he:vxor x u.1=y:=by rw[h,vxor_cancel]
   rw[if_pos h,he];simp;grind
 · have he:vxor x u.1≠y:=by intro hh;apply h;rw[←hh,vxor_cancel]
   simp [h,he];grind
#print axioms pauliAction_mul
#print axioms dot_sign_cancellation

def PhaseLaw {n:Nat}(P:Label n→Prop)(φ:Label n→F):Prop:=
 φ zero=1∧∀u v,P u→P v→φ (add u v)=φ u*φ v*signF (dotBit u.2 v.1)
noncomputable def groupSum {n:Nat}(P:Label n→Prop)(φ:Label n→F)(ψ:Vec n→F)(x:Vec n):F:=
 sumOn (elems P) (fun u=>φ u*pauliAction u ψ x)
theorem groupSum_translation {n:Nat}(P:Label n→Prop)(hP:Subspace P)(φ:Label n→F)(ψ:Vec n→F)
 (x:Vec n)(u:Label n)(hu:P u):
 sumOn (elems P) (fun v=>φ (add u v)*pauliAction (add u v) ψ x)=groupSum P φ ψ x:=by
 have hp:=subspace_translate_perm P hP u hu
 have hh:=sumOn_perm _ _ hp (fun w=>φ w*pauliAction w ψ x)
 rw[sumOn_map] at hh
 unfold groupSum
 rw[←hh]
 apply sumOn_congr
 intro v _
 change φ (add u v)*pauliAction (add u v) ψ x=φ (add v u)*pauliAction (add v u) ψ x
 rw[add_comm u v]
theorem groupSum_mul {n:Nat}(P:Label n→Prop)(hP:Subspace P)(φ:Label n→F)(hφ:PhaseLaw P φ)
 (ψ:Vec n→F)(x:Vec n):
 groupSum P φ (groupSum P φ ψ) x=(card P:F)*groupSum P φ ψ x:=by
 unfold groupSum
 have hrow:∀u,u∈elems P→
   φ u*pauliAction u (fun z=>sumOn (elems P) (fun v=>φ v*pauliAction v ψ z)) x=
   sumOn (elems P) (fun v=>φ (add u v)*pauliAction (add u v) ψ x):=by
   intro u hu
   have h0:φ u*pauliAction u (fun z=>sumOn (elems P) (fun v=>φ v*pauliAction v ψ z)) x=
      sumOn (elems P) (fun v=>φ u*φ v*pauliAction u (pauliAction v ψ) x):=by
     unfold pauliAction
     rw[←sumOn_mul_left,←sumOn_mul_left]
     apply sumOn_congr
     intro v _
     grind
   rw[h0]
   apply sumOn_congr
   intro v hv
   rw[pauliAction_mul u v ψ x,hφ.2 u v ((mem_elems P u).mp hu) ((mem_elems P v).mp hv)]
   grind
 have hm:sumOn (elems P) (fun u=>φ u*pauliAction u (fun z=>sumOn (elems P) (fun v=>φ v*pauliAction v ψ z)) x)=
   sumOn (elems P) (fun _=>sumOn (elems P) (fun v=>φ v*pauliAction v ψ x)):=by
   apply sumOn_congr
   intro u hu
   rw[hrow u hu]
   exact groupSum_translation P hP φ ψ x u ((mem_elems P u).mp hu)
 rw[hm,sumOn_const]
 rfl
theorem groupSum_scale {n:Nat}(P:Label n→Prop)(φ:Label n→F)(ψ:Vec n→F)(a:F)(x:Vec n):
 groupSum P φ (fun z=>a*ψ z) x=a*groupSum P φ ψ x:=by
 unfold groupSum
 rw[←sumOn_mul_left]
 apply sumOn_congr
 intro u _
 unfold pauliAction;grind
theorem groupSum_add {n:Nat}(P:Label n→Prop)(φ:Label n→F)(ψ χ:Vec n→F)(x:Vec n):
 groupSum P φ (fun z=>ψ z+χ z) x=groupSum P φ ψ x+groupSum P φ χ x:=by
 unfold groupSum
 rw[←sumOn_add]
 apply sumOn_congr
 intro u _
 unfold pauliAction;grind
noncomputable def densityAction {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(ψ:Vec n→F)(x:Vec n):F:=
 (1/(2:F)^maskCount S)*groupSum (On L S) φ ψ x
theorem phaseLaw_on {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(h:PhaseLaw L φ):PhaseLaw (On L S) φ:=
 ⟨h.1,fun u v hu hv=>h.2 u v hu.1 hv.1⟩
theorem density_square {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (ψ:Vec n→F)(x:Vec n):
 densityAction L S φ (densityAction L S φ ψ) x=
 ((card (On L S):F)/(2:F)^maskCount S)*densityAction L S φ ψ x:=by
 unfold densityAction
 rw[groupSum_scale,groupSum_mul _ (on_subspace L S hL) φ (phaseLaw_on L S φ hφ)]
 grind
theorem density_add {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(ψ χ:Vec n→F)(x:Vec n):
 densityAction L S φ (fun z=>ψ z+χ z) x=densityAction L S φ ψ x+densityAction L S φ χ x:=by
 unfold densityAction
 rw[groupSum_add];grind
theorem density_scale {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(ψ:Vec n→F)(a:F)(x:Vec n):
 densityAction L S φ (fun z=>a*ψ z) x=a*densityAction L S φ ψ x:=by
 unfold densityAction
 rw[groupSum_scale];grind
noncomputable def densityMatrix {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(x y:Vec n):F:=
 (1/(2:F)^maskCount S)*sumOn (elems (On L S)) (fun u=>φ u*matrixEntry u x y)
theorem density_basis {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(x y:Vec n):
 (open Classical in densityAction L S φ (fun z=>if z=y then (1:F) else 0) x=densityMatrix L S φ x y):=by
 classical
 unfold densityAction densityMatrix groupSum
 apply congrArg (fun a=> (1/(2:F)^maskCount S)*a)
 apply sumOn_congr
 intro u _
 rw[pauliAction_basis]
theorem density_matrix_action {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(ψ:Vec n→F)(x:Vec n)
 (hx:supportedVec S x):
 densityAction L S φ ψ x=sumOn (listSupportedVec S) (fun y=>densityMatrix L S φ x y*ψ y):=by
 classical
 have hRow:∀u,u∈elems (On L S)→pauliAction u ψ x=sumOn (listSupportedVec S) (fun y=>matrixEntry u x y*ψ y):=by
   intro u hu
   have hs:Supported S u:=((mem_elems _ _).mp hu).2
   have hy:supportedVec S (vxor x u.1):=vxor_supported S x u.1 hx (fun i hi=>(hs i hi).1)
   have hm:(fun y=>matrixEntry u x y*ψ y)=(fun y=>if y=vxor x u.1 then signF (dotBit u.2 y)*ψ y else 0):=by
     funext y
     unfold matrixEntry
     by_cases h:x=vxor y u.1
     · have he: y=vxor x u.1:=by
         have hh:=congrArg (fun z=>vxor z u.1) h
         rw[vxor_cancel] at hh;exact hh.symm
       rw[if_pos h,if_pos he]
     · have he:y≠vxor x u.1:=by
         intro hh;apply h;rw[hh,vxor_cancel]
       rw[if_neg h,if_neg he];grind
   rw[hm,sumOn_delta _ (listSupportedVec_nodup S) _ ((listSupportedVec_mem S _).mpr hy)]
   rfl
 unfold densityAction densityMatrix groupSum
 have he: (fun y=>1/(2:F)^maskCount S*sumOn (elems (On L S)) (fun u=>φ u*matrixEntry u x y)*ψ y)=
   (fun y=>1/(2:F)^maskCount S*(sumOn (elems (On L S)) (fun u=>φ u*matrixEntry u x y)*ψ y)):=by funext y;grind
 rw[he,sumOn_mul_left (listSupportedVec S)]
 apply congrArg (fun a=>(1/(2:F)^maskCount S)*a)
 have hf: (fun y=>sumOn (elems (On L S)) (fun u=>φ u*matrixEntry u x y)*ψ y)=
   (fun y=>sumOn (elems (On L S)) (fun u=>φ u*(matrixEntry u x y*ψ y))) :=by
   funext y;rw[←sumOn_mul_right];apply sumOn_congr;intro u _;grind
 rw[hf,←sumOn_swap]
 apply sumOn_congr
 intro u hu
 rw[hRow u hu,sumOn_mul_left]
noncomputable def tracePauli {n:Nat}(S:Mask n)(u:Label n):F:=
 sumOn (listSupportedVec S) (fun x=>matrixEntry u x x)
theorem tracePauli_supported {n:Nat}(S:Mask n)(u:Label n)(hu:Supported S u)(h2:(2:F)≠0):
 tracePauli (F:=F) S u=(open Classical in if u=zero then (2:F)^maskCount S else 0):=by
 classical
 unfold tracePauli
 by_cases h:u=zero
 · rw[if_pos h,h]
   have hm:(fun x:Vec n=>matrixEntry (F:=F) zero x x)=(fun _=>1):=by
     funext x
     unfold matrixEntry
     change (if x=vxor x zvec then signF (dotBit zvec x) else 0)=1
     rw[vxor_zero,dotBit_zero,if_pos rfl]
     rfl
   rw[hm,sumOn_const,listSupportedVec_length,natCast_pow_two];grind
 · rw[if_neg h]
   by_cases hx:u.1=zvec
   · have hz:u.2≠zvec:=by intro hh;apply h;exact Prod.ext hx hh
     have hbit:∃i,u.2 i=true:=by
       by_cases hh:∃i,u.2 i=true
       · exact hh
       · exfalso;apply hz;funext i
         cases he:u.2 i
         · rfl
         · exact False.elim (hh ⟨i,he⟩)
     obtain ⟨i,hi⟩:=hbit
     have hS:S i=true:=by
       cases he:S i
       · have hh:=(hu i he).2;rw[hi] at hh;contradiction
       · rfl
     have hm:(fun x=>matrixEntry (F:=F) u x x)=(fun x=>signF (dotBit u.2 x)):=by
       funext x;unfold matrixEntry;rw[hx,vxor_zero,if_pos rfl]
     rw[hm]
     exact dot_sign_cancellation S u.2 h2 i hS hi
   · have hm:(fun x=>matrixEntry (F:=F) u x x)=(fun _=>0):=by
       funext x;unfold matrixEntry
       have he:x≠vxor x u.1:=by intro he;apply hx;apply vxor_eq_left_zero u.1 x;rw[vxor_comm u.1 x,←he]
       rw[if_neg he]
     rw[hm,sumOn_zero]
theorem density_trace_one {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0):
 sumOn (listSupportedVec S) (fun x=>densityMatrix L S φ x x)=1:=by
 classical
 unfold densityMatrix
 rw[sumOn_mul_left,sumOn_swap]
 have hm:(fun u=>sumOn (listSupportedVec S) (fun x=>φ u*matrixEntry u x x))=(fun u=>φ u*tracePauli S u):=by
   funext u;unfold tracePauli;rw[sumOn_mul_left]
 rw[hm]
 have he:sumOn (elems (On L S)) (fun u=>φ u*tracePauli S u)=sumOn (elems (On L S)) (fun u=>if u=zero then φ u*(2:F)^maskCount S else 0):=by
   apply sumOn_congr
   intro u hu
   rw[tracePauli_supported S u ((mem_elems _ _).mp hu).2 h2]
   split <;> grind
 rw[he,sumOn_delta _ (elems_nodup _) zero ((mem_elems _ _).mpr (on_subspace L S hL).1)]
 rw[hφ.1]
 have hh:=pow_two_nonzero h2 (maskCount S)
 grind
#print axioms density_square
#print axioms density_trace_one
noncomputable def partialTraceEntry {n:Nat}(S:Mask n)(u:Label n)(a b:Vec n):F:=
 sumOn (listSupportedVec (compMask S)) (fun t=>matrixEntry u (vxor a t) (vxor b t))
theorem xor_balance {n:Nat}(a b t x:Vec n): vxor a t=vxor (vxor b t) x↔a=vxor b x:=by
 have hRight:vxor (vxor b t) x=vxor (vxor b x) t:=by rw[vxor_assoc,vxor_comm t x,←vxor_assoc]
 rw[hRight]
 constructor
 · intro h;have hh:=congrArg (fun z=>vxor z t) h;rw[vxor_cancel,vxor_cancel] at hh;exact hh
 · intro h;rw[h]

theorem supportedVec_of_shift_eq {n:Nat}(S:Mask n)(a b x:Vec n)(ha:supportedVec S a)(hb:supportedVec S b)
 (h:a=vxor b x):supportedVec S x:=by
 have he:x=vxor a b:=by
   rw[h,vxor_comm b x,vxor_cancel]
 rw[he]
 exact vxor_supported S a b ha hb
theorem partial_pauli_trace {n:Nat}(S:Mask n)(u:Label n)(a b:Vec n)(ha:supportedVec S a)(hb:supportedVec S b)(h2:(2:F)≠0):
 partialTraceEntry (F:=F) S u a b=(open Classical in if Supported S u then (2:F)^maskCount (compMask S)*matrixEntry u a b else 0):=by
 classical
 unfold partialTraceEntry
 by_cases h:a=vxor b u.1
 · have hx:supportedVec S u.1:=supportedVec_of_shift_eq S a b u.1 ha hb h
   have hm:(fun t=>matrixEntry (F:=F) u (vxor a t) (vxor b t))=
     (fun t=>signF (dotBit u.2 b)*signF (dotBit u.2 t)):=by
     funext t
     unfold matrixEntry
     rw[if_pos ((xor_balance a b t u.1).mpr h),dotBit_add_right,signF_xor]
   rw[hm,sumOn_mul_left]
   by_cases hz:supportedVec S u.2
   · have hSup:Supported S u:=(supported_label_components S u).mpr ⟨hx,hz⟩
     rw[if_pos hSup]
     have hsum:sumOn (listSupportedVec (compMask S)) (fun t=>signF (F:=F) (dotBit u.2 t))=(2:F)^maskCount (compMask S):=by
       have hconst:sumOn (listSupportedVec (compMask S)) (fun t=>signF (F:=F) (dotBit u.2 t))=
          sumOn (listSupportedVec (compMask S)) (fun _=>1):=by
         apply sumOn_congr
         intro t ht
         rw[dotBit_disjoint S (compMask S) (comp_disjoint S) u.2 t hz ((listSupportedVec_mem _ _).mp ht)]
         rfl
       rw[hconst,sumOn_const,listSupportedVec_length,natCast_pow_two];grind
     rw[hsum]
     unfold matrixEntry
     rw[if_pos h];grind
   · have hSup:¬Supported S u:=fun hSup=>hz ((supported_label_components S u).mp hSup).2
     rw[if_neg hSup]
     have hzbit:∃i:Fin n,S i=false∧u.2 i=true:=by
       by_cases hh:∃i:Fin n,S i=false∧u.2 i=true
       · exact hh
       · exfalso;apply hz
         intro i hi
         cases he:u.2 i
         · rfl
         · exact False.elim (hh ⟨i,hi,he⟩)
     obtain ⟨i,hSi,hzi⟩:=hzbit
     have hi:compMask S i=true:=by unfold compMask;rw[hSi];rfl
     rw[dot_sign_cancellation (compMask S) u.2 h2 i hi hzi]
     grind
 · have hm:(fun t=>matrixEntry (F:=F) u (vxor a t) (vxor b t))=(fun _=>0):=by
     funext t
     unfold matrixEntry
     rw[if_neg (fun hh=>h ((xor_balance a b t u.1).mp hh))]
   rw[hm,sumOn_zero]
   split
   · unfold matrixEntry;rw[if_neg h];grind
   · rfl
noncomputable def partialTraceDensity {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(a b:Vec n):F:=
 sumOn (listSupportedVec (compMask S)) (fun t=>densityMatrix L fullMask φ (vxor a t) (vxor b t))
theorem on_support_filter_perm {n:Nat}(L:Label n→Prop)(S:Mask n):
 (open Classical in ((elems (On L fullMask)).filter (fun u=>decide (Supported S u))).Perm (elems (On L S))):=by
 classical
 apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (elems_nodup _)) (elems_nodup _)).mpr
 intro u
 rw[List.mem_filter,mem_elems,mem_elems,decide_eq_true_eq]
 unfold On
 constructor
 · rintro ⟨⟨hu,_⟩,hs⟩;exact ⟨hu,hs⟩
 · rintro ⟨hu,hs⟩;exact ⟨⟨hu,full_support u⟩,hs⟩
theorem partial_trace_stabilizer {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(a b:Vec n)
 (ha:supportedVec S a)(hb:supportedVec S b)(h2:(2:F)≠0):
 partialTraceDensity L S φ a b=densityMatrix L S φ a b:=by
 classical
 unfold partialTraceDensity densityMatrix
 rw[mask_count_full,sumOn_mul_left,sumOn_swap]
 have hm: (fun u=>sumOn (listSupportedVec (compMask S)) (fun t=>φ u*matrixEntry u (vxor a t) (vxor b t)))=
   (fun u=>φ u*partialTraceEntry S u a b):=by
   funext u;unfold partialTraceEntry;rw[sumOn_mul_left]
 rw[hm]
 have he: (fun u=>φ u*partialTraceEntry S u a b)=
   (fun u=>if Supported S u then (2:F)^maskCount (compMask S)*(φ u*matrixEntry u a b) else 0):=by
   funext u
   rw[partial_pauli_trace S u a b ha hb h2]
   split <;> grind
 rw[he]
 have hI:=sumOn_filter (elems (On L fullMask)) (fun u=>decide (Supported S u))
   (fun u=>(2:F)^maskCount (compMask S)*(φ u*matrixEntry u a b))
 simp only[decide_eq_true_eq] at hI
 rw[←hI]
 rw[sumOn_perm _ _ (on_support_filter_perm L S),sumOn_mul_left]
 have hN:maskCount S+maskCount (compMask S)=n:=mask_count_comp S
 have hadd:∀a b:Nat,(2:F)^(a+b)=(2:F)^a*(2:F)^b:=by
   intro a b
   induction b with
   | zero=>simp [Semiring.pow_zero];grind
   | succ k ih=>rw[Nat.add_succ,Semiring.pow_succ,ih,Semiring.pow_succ];grind
 have hpow:((2:F)^n)=((2:F)^maskCount S)*((2:F)^maskCount (compMask S)):=(congrArg (fun k:Nat=>(2:F)^k) hN.symm).trans (hadd _ _)
 rw[hpow]
 have hA:=pow_two_nonzero h2 (maskCount S)
 have hB:=pow_two_nonzero h2 (maskCount (compMask S))
 grind
theorem density_matrix_square {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (a b:Vec n)(ha:supportedVec S a):
 sumOn (listSupportedVec S) (fun z=>densityMatrix L S φ a z*densityMatrix L S φ z b)=
 ((card (On L S):F)/(2:F)^maskCount S)*densityMatrix L S φ a b:=by
 classical
 have h:=density_square L S hL φ hφ (fun z=>if z=b then (1:F) else 0) a
 rw[density_matrix_action L S φ _ a ha] at h
 have hm:(fun z=>densityMatrix L S φ a z*densityAction L S φ (fun z=>if z=b then (1:F) else 0) z)=
   (fun z=>densityMatrix L S φ a z*densityMatrix L S φ z b):=by
   funext z;rw[density_basis]
 rw[hm,density_basis] at h
 exact h
noncomputable def entropyBits {n:Nat}(L:Label n→Prop)(S:Mask n):Nat:=maskCount S-rank (On L S)
theorem entropy_rank_eq_bits {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L):
 entropyRank L S=(entropyBits L S:Int):=by
 have h:=rank_on_isotropic_bound L S hL hIso
 unfold entropyRank entropyBits;omega
theorem density_flat_scale {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L)(h2:(2:F)≠0):
 ((card (On L S):F)/(2:F)^maskCount S)=1/(2:F)^entropyBits L S:=by
 have hle:=rank_on_isotropic_bound L S hL hIso
 have hr:=card_eq_pow_rank (On L S) (on_subspace L S hL)
 rw[hr,natCast_pow_two]
 have hsum:rank (On L S)+entropyBits L S=maskCount S:=by unfold entropyBits;omega
 have hp:(2:F)^maskCount S=(2:F)^rank (On L S)*(2:F)^entropyBits L S:=by
   rw[←hsum]
   induction entropyBits L S with
   | zero=>simp [Semiring.pow_zero];grind
   | succ k ih=>rw[Nat.add_succ,Semiring.pow_succ,ih,Semiring.pow_succ];grind
 rw[hp]
 have hA:=pow_two_nonzero h2 (rank (On L S))
 have hB:=pow_two_nonzero h2 (entropyBits L S)
 grind
theorem actual_density_spectral_values {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(ψ:Vec n→F)(lam:F)
 (hNZ:∃a,supportedVec S a∧ψ a≠0)
 (hEig:∀x,supportedVec S x→densityAction L S φ ψ x=lam*ψ x):
 lam=0∨lam=1/(2:F)^entropyBits L S:=by
 obtain ⟨a,ha,hψ⟩:=hNZ
 have h:=density_square L S hL φ hφ ψ a
 rw[density_flat_scale L S hL hIso h2,density_matrix_action L S φ _ a ha,hEig a ha] at h
 have hm:sumOn (listSupportedVec S) (fun z=>densityMatrix L S φ a z*densityAction L S φ ψ z)=
   sumOn (listSupportedVec S) (fun z=>lam*(densityMatrix L S φ a z*ψ z)):=by
   apply sumOn_congr
   intro z hz
   rw[hEig z ((listSupportedVec_mem S z).mp hz)];grind
 rw[hm,sumOn_mul_left,←density_matrix_action L S φ ψ a ha,hEig a ha] at h
 grind
#print axioms partial_trace_stabilizer
#print axioms density_matrix_square
#print axioms actual_density_spectral_values

structure StarField (star:F→F):Prop where
 zero:star 0=0
 one:star 1=1
 add:∀a b,star (a+b)=star a+star b
 mul:∀a b,star (a*b)=star a*star b
 neg:∀a,star (-a)= -(star a)
 div:∀a b,star (a/b)=star a/star b
theorem star_pow_two (star:F→F)(h:StarField star)(n:Nat):star ((2:F)^n)=(2:F)^n:=by
 have h2:star 2=2:=by
   have he:(1:F)+1=2:=by grind
   rw[←he,h.add,h.one]
 induction n with
 | zero=>rw[Semiring.pow_zero,h.one]
 | succ n ih=>rw[Semiring.pow_succ,h.mul,ih,h2]
theorem star_signF (star:F→F)(h:StarField star)(b:Bool):star (signF b)=signF b:=by
 cases b
 · change star 1=1;exact h.one
 · change star (-1)= -1;rw[h.neg,h.one]
theorem star_sumOn {α:Type}(star:F→F)(h:StarField star)(l:List α)(f:α→F):
 star (sumOn l f)=sumOn l (fun x=>star (f x)):=by
 induction l with
 | nil=>rw[sumOn,sumOn,h.zero]
 | cons a xs ih=>rw[sumOn,sumOn,h.add,ih]
theorem transpose_entry {n:Nat}(u:Label n)(a b:Vec n):
 matrixEntry (F:=F) u b a=signF (dotBit u.2 u.1)*matrixEntry u a b:=by
 classical
 unfold matrixEntry
 by_cases h:a=vxor b u.1
 · have he:b=vxor a u.1:=by rw[h,vxor_cancel]
   rw[if_pos he,if_pos h,h,dotBit_add_right,signF_xor];grind
 · have he:b≠vxor a u.1:=by intro hb;apply h;rw[hb,vxor_cancel]
   rw[if_neg he,if_neg h];grind
theorem star_entry {n:Nat}(star:F→F)(h:StarField star)(u:Label n)(a b:Vec n):star (matrixEntry u a b)=matrixEntry u a b:=by
 classical
 unfold matrixEntry
 split
 · rw[star_signF star h]
 · exact h.zero
theorem stabilizer_phase_star {n:Nat}(L:Label n→Prop)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (star:F→F)(hunit:∀u,L u→star (φ u)*φ u=1)(u:Label n)(hu:L u):
 star (φ u)=φ u*signF (dotBit u.2 u.1):=by
 have h:=hφ.2 u u hu hu
 rw[add_self,hφ.1] at h
 have hh:=hunit u hu
 grind
theorem density_hermitian {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(hφ:PhaseLaw L φ)
 (star:F→F)(hStar:StarField star)(hunit:∀u,L u→star (φ u)*φ u=1)(a b:Vec n):
 star (densityMatrix L S φ a b)=densityMatrix L S φ b a:=by
 unfold densityMatrix
 rw[hStar.mul,hStar.div,hStar.one,star_pow_two star hStar,star_sumOn star hStar]
 apply congrArg (fun x=>(1/(2:F)^maskCount S)*x)
 apply sumOn_congr
 intro u hu
 rw[hStar.mul,star_entry star hStar,stabilizer_phase_star L φ hφ star hunit u ((mem_elems _ _).mp hu).1,transpose_entry]
 cases h:dotBit u.2 u.1 <;> unfold signF <;> grind
theorem density_flat_square {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L)(φ:Label n→F)
 (hφ:PhaseLaw L φ)(h2:(2:F)≠0)(ψ:Vec n→F)(x:Vec n):
 densityAction L S φ (densityAction L S φ ψ) x=(1/(2:F)^entropyBits L S)*densityAction L S φ ψ x:=by
 rw[density_square L S hL φ hφ,density_flat_scale L S hL hIso h2]
theorem density_direct_eigenspace_split {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(ψ:Vec n→F):
 ∃ψPlus ψZero:Vec n→F,
 (∀x,ψ x=ψPlus x+ψZero x)∧
 (∀x,densityAction L S φ ψPlus x=(1/(2:F)^entropyBits L S)*ψPlus x)∧
 (∀x,densityAction L S φ ψZero x=0):=by
 let c:=(2:F)^entropyBits L S
 let plus:=fun x=>c*densityAction L S φ ψ x
 let zeroPart:=fun x=>ψ x-plus x
 have hc:c≠0:=pow_two_nonzero h2 _
 refine ⟨plus,zeroPart,fun x=>by unfold zeroPart;grind,?_ ,?_⟩
 · intro x
   unfold plus
   rw[density_scale,density_flat_square L S hL hIso φ hφ h2]
   change c*((1/(2:F)^entropyBits L S)*densityAction L S φ ψ x)=
     (1/(2:F)^entropyBits L S)*(c*densityAction L S φ ψ x)
   grind
 · intro x
   have he:zeroPart=(fun z=>ψ z+(-1:F)*plus z):=by funext z;unfold zeroPart;grind
   rw[he,density_add,density_scale]
   unfold plus
   rw[density_scale,density_flat_square L S hL hIso φ hφ h2]
   change densityAction L S φ ψ x+(-1:F)*(c*((1/c)*densityAction L S φ ψ x))=0
   grind
def EigenList {n:Nat}(L:Label n→Prop)(S:Mask n)(φ:Label n→F)(values:List F):Prop:=
 values.length=(listSupportedVec S).length ∧
 sumOn values (fun x=>x)=sumOn (listSupportedVec S) (fun x=>densityMatrix L S φ x x)∧
 ∀lam,lam∈values→∃ψ:Vec n→F,(∃x,supportedVec S x∧ψ x≠0)∧∀x,supportedVec S x→densityAction L S φ ψ x=lam*ψ x
theorem spectral_entropy_rank {n:Nat}(L:Label n→Prop)(S:Mask n)(hL:Subspace L)(hIso:Isotropic L)
 (φ:Label n→F)(hφ:PhaseLaw L φ)(h2:(2:F)≠0)(values:List F)(hEig:EigenList L S φ values)
 (log2:F→F)(hLog:log2 (1/(2:F)^entropyBits L S)= -(entropyBits L S:F)):
 sumOn values (fun lam=> -(lam*log2 lam))=(entropyBits L S:F):=by
 have hSum:sumOn values (fun x=>x)=1:=hEig.2.1.trans (density_trace_one L S hL φ hφ h2)
 have he:sumOn values (fun lam=> -(lam*log2 lam))=sumOn values (fun lam=>(entropyBits L S:F)*lam):=by
   apply sumOn_congr
   intro lam hlam
   obtain ⟨ψ,hNZ,hψ⟩:=hEig.2.2 lam hlam
   cases actual_density_spectral_values L S hL hIso φ hφ h2 ψ lam hNZ hψ with
   | inl h=>rw[h];grind
   | inr h=>rw[h,hLog];grind
 rw[he,sumOn_mul_left,hSum];grind
#print axioms density_hermitian
#print axioms density_direct_eigenspace_split
#print axioms spectral_entropy_rank

end Field
end R04PauliOperator

