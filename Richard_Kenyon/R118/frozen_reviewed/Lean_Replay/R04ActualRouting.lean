
import R04PackedCSS
namespace R04ActualRouting
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator
set_option maxHeartbeats 1500000
theorem vRestrict_xor {n:Nat}(S:Mask n)(a b:Vec n):vRestrict S (vxor a b)=vxor (vRestrict S a) (vRestrict S b):=by
 funext i
 change (S i && (a i != b i))=((S i&&a i) != (S i&&b i))
 cases S i <;> cases a i <;> cases b i <;> rfl
theorem vRestrict_split {n:Nat}(S:Mask n)(a:Vec n):vxor (vRestrict (compMask S) a) (vRestrict S a)=a:=by
 funext i;unfold vxor vRestrict compMask;cases S i <;> cases a i <;> rfl
theorem restrict_eq_shift_iff {n:Nat}(S:Mask n)(a b t:Vec n):
 vRestrict S (vxor a t)=vRestrict S (vxor b t)↔vRestrict S a=vRestrict S b:=by
 rw[vRestrict_xor,vRestrict_xor]
 constructor
 · intro h;have hh:=congrArg (fun z=>vxor z (vRestrict S t)) h
   rw[vxor_cancel,vxor_cancel] at hh;exact hh
 · intro h;rw[h]
theorem xor_supported_complement_of_equal {n:Nat}(S:Mask n)(a b:Vec n)(h:vRestrict S a=vRestrict S b):
 supportedVec (compMask S) (vxor a b):=by
 intro i hi
 have hS:S i=true:=by unfold compMask at hi;cases he:S i <;> simp_all
 have hh:=congrArg (fun z=>z i) h
 change (S i&&a i)=(S i&&b i) at hh
 rw[hS] at hh
 change a i=b i at hh
 unfold vxor;rw[hh];cases b i <;> rfl
theorem restrict_neq_coordinate {n:Nat}(S:Mask n)(a b:Vec n)(h:vRestrict S a≠vRestrict S b):
 ∃i,S i=true∧(vxor a b) i=true:=by
 classical
 by_cases hh:∃i,S i=true∧(vxor a b) i=true
 · exact hh
 · exfalso;apply h;funext i
   unfold vRestrict
   cases hS:S i
   · rfl
   · have h0:(vxor a b) i=false:=by
       cases he:(vxor a b) i
       · rfl
       · exact False.elim (hh ⟨i,hS,he⟩)
     unfold vxor at h0
     cases ha:a i <;> cases hb:b i <;> simp_all
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
abbrev Matrix (n:Nat)(F:Type):=Vec n→Vec n→F
noncomputable def monomialConjugate {n:Nat}(u:Label n)(ρ:Matrix n F)(a b:Vec n):F:=
 sumOn (allVec n) (fun x=>sumOn (allVec n) (fun y=>matrixEntry u a x*ρ x y*matrixEntry u b y))
theorem monomial_conjugate_formula {n:Nat}(u:Label n)(ρ:Matrix n F)(a b:Vec n):
 monomialConjugate u ρ a b=signF (dotBit u.2 (vxor a b))*ρ (vxor a u.1) (vxor b u.1):=by
 classical
 unfold monomialConjugate
 have he:∀x:Vec n,sumOn (allVec n) (fun y=>matrixEntry u a x*ρ x y*matrixEntry u b y)=
    matrixEntry u a x*ρ x (vxor b u.1)*signF (dotBit u.2 (vxor b u.1)):=by
   intro x
   have hf:(fun y=>matrixEntry u a x*ρ x y*matrixEntry u b y)=
     (fun y=>if y=vxor b u.1 then matrixEntry u a x*ρ x y*signF (dotBit u.2 y) else 0):=by
     funext y
     have hEq:b=vxor y u.1↔y=vxor b u.1:=by
       constructor
       · intro h;have hh:=congrArg (fun z=>vxor z u.1) h;rw[vxor_cancel] at hh;exact hh.symm
       · intro h;rw[h,vxor_cancel]
     unfold matrixEntry
     by_cases h:y=vxor b u.1
     · rw[if_pos (hEq.mpr h),if_pos h]
     · rw[if_neg (fun hh=>h (hEq.mp hh)),if_neg h];grind
   rw[hf,sumOn_delta _ (allVec_nodup n) _ (allVec_mem _)]
 have hOuter:(fun x=>sumOn (allVec n) (fun y=>matrixEntry u a x*ρ x y*matrixEntry u b y))=
  (fun x=>if x=vxor a u.1 then signF (dotBit u.2 x)*ρ x (vxor b u.1)*signF (dotBit u.2 (vxor b u.1)) else 0):=by
   funext x
   rw[he]
   unfold matrixEntry
   have hEq:a=vxor x u.1↔x=vxor a u.1:=by
     constructor
     · intro h;have hh:=congrArg (fun z=>vxor z u.1) h;rw[vxor_cancel] at hh;exact hh.symm
     · intro h;rw[h,vxor_cancel]
   by_cases h:x=vxor a u.1
   · rw[if_pos (hEq.mpr h),if_pos h]
   · rw[if_neg (fun hh=>h (hEq.mp hh)),if_neg h];grind
 rw[hOuter,sumOn_delta _ (allVec_nodup n) _ (allVec_mem _)]
 rw[dotBit_add_right,dotBit_add_right,dotBit_add_right,signF_xor,signF_xor,signF_xor]
 cases ha:dotBit u.2 a <;> cases hb:dotBit u.2 b <;> cases hu:dotBit u.2 u.1 <;> unfold signF <;> grind
noncomputable def dephaseEntry {n:Nat}(T:Mask n)(ρ:Matrix n F)(a b:Vec n):F:=
 (1/(2:F)^maskCount T)*sumOn (listSupportedVec T) (fun z=>signF (dotBit z (vxor a b))*ρ a b)
theorem dephase_exact {n:Nat}(T:Mask n)(ρ:Matrix n F)(a b:Vec n)(h2:(2:F)≠0):
 dephaseEntry T ρ a b=(open Classical in if vRestrict T a=vRestrict T b then ρ a b else 0):=by
 classical
 unfold dephaseEntry
 rw[sumOn_mul_right]
 by_cases h:vRestrict T a=vRestrict T b
 · rw[if_pos h]
   have hx:=xor_supported_complement_of_equal T a b h
   have hs:sumOn (listSupportedVec T) (fun z=>signF (F:=F) (dotBit z (vxor a b)))=(2:F)^maskCount T:=by
     have hm:sumOn (listSupportedVec T) (fun z=>signF (F:=F) (dotBit z (vxor a b)))=
       sumOn (listSupportedVec T) (fun _=>1):=by
       apply sumOn_congr
       intro z hz
       rw[dotBit_disjoint T (compMask T) (comp_disjoint T) z (vxor a b) ((listSupportedVec_mem _ _).mp hz) hx]
       rfl
     rw[hm,sumOn_const,listSupportedVec_length,natCast_pow_two];grind
   rw[hs]
   have hn:=pow_two_nonzero h2 (maskCount T)
   grind
 · rw[if_neg h]
   obtain ⟨i,hi,hbit⟩:=restrict_neq_coordinate T a b h
   have hm:sumOn (listSupportedVec T) (fun z=>signF (F:=F) (dotBit z (vxor a b)))=
     sumOn (listSupportedVec T) (fun z=>signF (dotBit (vxor a b) z)):=by
     apply sumOn_congr
     intro z _;rw[dotBit_symm z (vxor a b)]
   rw[hm,dot_sign_cancellation T (vxor a b) h2 i hi hbit];grind
noncomputable def partialMatrix {n:Nat}(T:Mask n)(ρ:Matrix n F)(a b:Vec n):F:=
 sumOn (listSupportedVec T) (fun x=>ρ (vxor a x) (vxor b x))
noncomputable def twirlEntry {n:Nat}(T:Mask n)(ρ:Matrix n F)(a b:Vec n):F:=
 (1/(2:F)^maskCount T)*sumOn (listSupportedVec T) (fun x=>dephaseEntry T ρ (vxor a x) (vxor b x))
theorem actual_uniform_pauli_twirl {n:Nat}(T:Mask n)(ρ:Matrix n F)(a b:Vec n):
 twirlEntry T ρ a b=(1/(2:F)^maskCount T)*(1/(2:F)^maskCount T)*
  sumOn (listSupportedVec T) (fun x=>sumOn (listSupportedVec T) (fun z=>monomialConjugate (x,z) ρ a b)):=by
 unfold twirlEntry dephaseEntry
 rw[sumOn_mul_left]
 have hm:(fun x=>sumOn (listSupportedVec T) (fun z=>signF (dotBit z (vxor (vxor a x) (vxor b x)))*ρ (vxor a x) (vxor b x)))=
   (fun x=>sumOn (listSupportedVec T) (fun z=>monomialConjugate (x,z) ρ a b)):=by
   funext x
   apply sumOn_congr
   intro z _
   rw[monomial_conjugate_formula]
   have he:vxor (vxor a x) (vxor b x)=vxor a b:=by
     rw[vxor_assoc a x (vxor b x),vxor_comm x (vxor b x),vxor_cancel]
   rw[he,dotBit_symm z (vxor a b)]
 rw[hm]
 grind
theorem twirl_exact_partial_filler {n:Nat}(T:Mask n)(ρ:Matrix n F)(a b:Vec n)(h2:(2:F)≠0):
 twirlEntry T ρ a b=(open Classical in if vRestrict T a=vRestrict T b then
  (1/(2:F)^maskCount T)*partialMatrix T ρ (vRestrict (compMask T) a) (vRestrict (compMask T) b) else 0):=by
 classical
 unfold twirlEntry
 by_cases h:vRestrict T a=vRestrict T b
 · rw[if_pos h]
   have hm:(fun x=>dephaseEntry T ρ (vxor a x) (vxor b x))=(fun x=>ρ (vxor a x) (vxor b x)):=by
     funext x
     rw[dephase_exact T ρ _ _ h2,if_pos ((restrict_eq_shift_iff T a b x).mpr h)]
   rw[hm]
   apply congrArg (fun z=>(1/(2:F)^maskCount T)*z)
   unfold partialMatrix
   have hp:=supportedVec_translate_perm T (vRestrict T a) (vRestrict_supported T a)
   have hh:=sumOn_perm _ _ hp (fun x=>ρ (vxor (vRestrict (compMask T) a) x) (vxor (vRestrict (compMask T) b) x))
   rw[sumOn_map] at hh
   rw[←hh]
   apply sumOn_congr
   intro x _
   change ρ (vxor a x) (vxor b x)=
    ρ (vxor (vRestrict (compMask T) a) (vxor x (vRestrict T a))) (vxor (vRestrict (compMask T) b) (vxor x (vRestrict T a)))
   rw[vxor_comm x (vRestrict T a),←vxor_assoc,←vxor_assoc,vRestrict_split T a,h,vRestrict_split T b]
 · rw[if_neg h]
   have hm:(fun x=>dephaseEntry T ρ (vxor a x) (vxor b x))=(fun _=>0):=by
     funext x
     rw[dephase_exact T ρ _ _ h2,if_neg (fun hh=>h ((restrict_eq_shift_iff T a b x).mp hh))]
   rw[hm,sumOn_zero];grind
#print axioms monomial_conjugate_formula
#print axioms dephase_exact
#print axioms actual_uniform_pauli_twirl
#print axioms twirl_exact_partial_filler
end Field
end R04ActualRouting

