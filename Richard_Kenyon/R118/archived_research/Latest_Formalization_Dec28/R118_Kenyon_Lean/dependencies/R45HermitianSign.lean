import R45BellProjector
namespace R45HermitianSign
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm R45AxisFourier R45MomentAssembly
variable {F:Type}[Field F]
def prodOn {α:Type}(l:List α)(f:α→F):F:=match l with | []=>1 | x::xs=>f x*prodOn xs f
theorem prod_congr {α:Type}(l:List α)(f g:α→F)(h:∀x,x∈l→f x=g x):prodOn l f=prodOn l g:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[prodOn,prodOn,h x (by simp),ih (fun y hy=>h y (List.mem_cons.mpr (Or.inr hy)))]
theorem prod_mul {α:Type}(l:List α)(f g:α→F):prodOn l (fun x=>f x*g x)=prodOn l f*prodOn l g:=by
 induction l with
 | nil=>simp[prodOn];grind
 | cons x xs ih=>rw[prodOn,prodOn,prodOn,ih];grind
theorem prod_nonzero {α:Type}(l:List α)(f:α→F)(h:∀x,x∈l→f x≠0):prodOn l f≠0:=by
 induction l with
 | nil=>change (1:F)≠0;grind
 | cons x xs ih=>
   rw[prodOn]
   have h1:=h x (by simp)
   have h2:=ih (fun y hy=>h y (List.mem_cons.mpr (Or.inr hy)))
   intro h0
   have hh:=congrArg (fun z=>z*(f x)⁻¹) h0
   grind
theorem prod_sign_parity {α:Type}(l:List α)(f:α→Bool):prodOn l (fun x=>signF (F:=F) (f x))=signF (parityOn l f):=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[prodOn,parityOn,ih,signF_xor]
def localPhase (I:F)(a:Axis)(b:Bool):F:=if b&&a.1&&a.2 then I else 1
def labelPhase (I:F)(u:Label n):F:=prodOn (List.finRange n) (fun i=>localPhase I (ai u i) true)
theorem zero_phase (I:F):labelPhase I (zero:Label n)=1:=by
 unfold labelPhase
 have hm:(fun i:Fin n=>localPhase I (ai zero i) true)=(fun _=>1):=by funext i;rfl
 rw[hm]
 induction List.finRange n with
 | nil=>rfl
 | cons x xs ih=>rw[prodOn,ih];grind
theorem phase_nonzero (I:F)(hI:I*I= -1)(u:Label n):labelPhase I u≠0:=by
 have hn:I≠0:=by intro h;rw[h] at hI;grind
 unfold labelPhase
 apply prod_nonzero
 intro i _
 unfold localPhase
 split
 · exact hn
 · grind
theorem label_axis_phase (I:F)(a:Fin n→Axis)(b:Vec n):
 labelPhase I (AxisLabel a b)=prodOn (List.finRange n) (fun i=>localPhase I (a i) (b i)):=by
 unfold labelPhase
 apply prod_congr
 intro i _
 unfold localPhase ai AxisLabel
 change (if true&&(b i&&(a i).1)&&(b i&&(a i).2) then I else 1)=(if b i&&(a i).1&&(a i).2 then I else 1)
 cases b i <;> cases (a i).1 <;> cases (a i).2 <;> rfl
theorem local_phase_product (I:F)(hI:I*I= -1)(a:Axis)(b c:Bool):
 localPhase I a b*localPhase I a c*signF ((b&&a.2)&&(c&&a.1))=localPhase I a (b != c):=by
 rcases a with ⟨a1,a2⟩
 cases a1 <;> cases a2 <;> cases b <;> cases c <;> unfold localPhase signF <;> simp <;> grind
theorem aligned_phase_product (I:F)(hI:I*I= -1)(a:Fin n→Axis)(b c:Vec n):
 labelPhase I (AxisLabel a b)*labelPhase I (AxisLabel a c)*signF (dotBit (AxisLabel a b).2 (AxisLabel a c).1)=
 labelPhase I (AxisLabel a (vxor b c)):=by
 rw[label_axis_phase,label_axis_phase,label_axis_phase]
 unfold dotBit
 rw[←prod_sign_parity,←prod_mul,←prod_mul]
 apply prod_congr
 intro i _
 exact local_phase_product I hI (a i) (b i) (c i)
def HermitianSigned (L:Label n→Prop)(φ:Label n→F)(I:F)(s:Label n→Bool):Prop:=
 ∀u,L u→φ u=signF (s u)*labelPhase I u
theorem sign_injective (b c:Bool)(h:(signF (F:=F) b)=signF c)(h2:(2:F)≠0):b=c:=by
 cases b <;> cases c <;> unfold signF at h <;> grind
theorem actual_axis_character (L:Label n→Prop)(hL:Subspace L)(φ:Label n→F)(hφ:PhaseLaw L φ)(I:F)(hI:I*I= -1)
 (s:Label n→Bool)(hs:HermitianSigned L φ I s)(h2:(2:F)≠0)(a:Fin n→Axis):
 SignCharacter (axisRestriction L a) (fun b=>s (AxisLabel a b)):=by
 constructor
 · change s (AxisLabel a zvec)=false
   rw[axis_label_zero]
   have h:=hs zero hL.1
   rw[hφ.1,zero_phase] at h
   apply sign_injective _ false _ h2
   unfold signF at *
   grind
 · intro b c hb hc
   have hu:L (AxisLabel a b):=hb
   have hv:L (AxisLabel a c):=hc
   have hw:L (AxisLabel a (vxor b c)):=by rw[axis_label_add];exact hL.2 _ _ hu hv
   have hphase:=hφ.2 (AxisLabel a b) (AxisLabel a c) hu hv
   rw[←axis_label_add,hs _ hw,hs _ hu,hs _ hv] at hphase
   have he:signF (F:=F) (s (AxisLabel a (vxor b c)))*labelPhase I (AxisLabel a (vxor b c))=
      signF (s (AxisLabel a b) != s (AxisLabel a c))*labelPhase I (AxisLabel a (vxor b c)):=by
     rw[hphase,signF_xor,←aligned_phase_product I hI a b c]
     grind
   have hn:=phase_nonzero I hI (AxisLabel a (vxor b c))
   have hsign:signF (F:=F) (s (AxisLabel a (vxor b c)))=signF (s (AxisLabel a b) != s (AxisLabel a c)):=by
     have hh:=congrArg (fun x=>x*(labelPhase I (AxisLabel a (vxor b c)))⁻¹) he;grind
   exact sign_injective _ _ hsign h2
theorem label_phase_square (I:F)(hI:I*I= -1)(u:Label n):
 labelPhase I u*labelPhase I u=signF (dotBit u.2 u.1):=by
 unfold labelPhase dotBit
 rw[←prod_mul,←prod_sign_parity]
 apply prod_congr
 intro i _
 unfold localPhase ai signF
 cases u.1 i <;> cases u.2 i <;> simp <;> grind
theorem phase_square_law (L:Label n→Prop)(φ:Label n→F)(hφ:PhaseLaw L φ)(u:Label n)(hu:L u):
 φ u*φ u=signF (dotBit u.2 u.1):=by
 have h:=hφ.2 u u hu hu
 rw[add_self,hφ.1] at h
 cases he:dotBit u.2 u.1 <;> unfold signF at h ⊢ <;> grind
theorem phase_sign_exists (L:Label n→Prop)(φ:Label n→F)(hφ:PhaseLaw L φ)(I:F)(hI:I*I= -1)(u:Label n)(hu:L u):
 ∃b:Bool,φ u=signF b*labelPhase I u:=by
 have h1:=phase_square_law L φ hφ u hu
 have h2:=label_phase_square I hI u
 have he:(φ u-labelPhase I u)*(φ u+labelPhase I u)=0:=by grind
 by_cases h:φ u=labelPhase I u
 · exact ⟨false,by unfold signF;grind⟩
 · have hn:φ u-labelPhase I u≠0:=by grind
   have hz:φ u+labelPhase I u=0:=by
     have hh:=congrArg (fun x=>x*(φ u-labelPhase I u)⁻¹) he;grind
   exact ⟨true,by unfold signF;grind⟩
noncomputable def phaseSign (φ:Label n→F)(I:F)(u:Label n):Bool:=open Classical in
 if φ u=labelPhase I u then false else true
theorem phaseSign_correct (L:Label n→Prop)(φ:Label n→F)(hφ:PhaseLaw L φ)(I:F)(hI:I*I= -1):
 HermitianSigned L φ I (phaseSign φ I):=by
 classical
 intro u hu
 unfold phaseSign
 by_cases h:φ u=labelPhase I u
 · rw[if_pos h];unfold signF;grind
 · rw[if_neg h]
   obtain ⟨b,hb⟩:=phase_sign_exists L φ hφ I hI u hu
   cases b
   · unfold signF at hb;exact False.elim (h (by grind))
   · exact hb
theorem physical_axis_character (L:Label n→Prop)(hL:Subspace L)(φ:Label n→F)(hφ:PhaseLaw L φ)(I:F)(hI:I*I= -1)(h2:(2:F)≠0)(a:Fin n→Axis):
 SignCharacter (axisRestriction L a) (fun b=>phaseSign φ I (AxisLabel a b)):=
 actual_axis_character L hL φ hφ I hI _ (phaseSign_correct L φ hφ I hI) h2 a
section Physical
local instance : NatCast F:=Semiring.natCast
noncomputable def basisVec (x:Vec n):Vec n→F:=open Classical in fun y=>if y=x then 1 else 0
noncomputable def rawMoment (L:Label n→Prop)(S:Mask n)(φ:Label n→F)(u:Label n):F:=
 sumOn (listSupportedVec S) (fun x=>densityAction L S φ (pauliAction u (basisVec x)) x)
noncomputable def hermitianMoment (L:Label n→Prop)(S:Mask n)(φ:Label n→F)(I:F)(u:Label n):F:=
 labelPhase I u*rawMoment L S φ u
theorem raw_moment_matrix_trace (L:Label n→Prop)(S:Mask n)(φ:Label n→F)(u:Label n):
 rawMoment L S φ u=sumOn (listSupportedVec S) (fun x=>sumOn (listSupportedVec S) (fun y=>densityMatrix L S φ x y*matrixEntry u y x)):=by
 unfold rawMoment
 apply sumOn_congr
 intro x hx
 rw[density_matrix_action L S φ _ _ ((listSupportedVec_mem _ _).mp hx)]
 apply sumOn_congr
 intro y _
 unfold basisVec
 rw[pauliAction_basis]
theorem raw_moment_formula (L:Label n→Prop)(S:Mask n)(φ:Label n→F)(u:Label n)(hu:Supported S u)(h2:(2:F)≠0):
 rawMoment L S φ u=(open Classical in if L u then φ u*signF (dotBit u.2 u.1) else 0):=by
 classical
 unfold rawMoment densityAction groupSum
 rw[sumOn_mul_left,sumOn_swap]
 have he:(fun v:Label n=>sumOn (listSupportedVec S) (fun x=>φ v*pauliAction v (pauliAction u (basisVec x)) x))=
   (fun v=>φ v*signF (dotBit v.2 u.1)*tracePauli S (add v u)):=by
   funext v
   have hh:(fun x:Vec n=>φ v*pauliAction v (pauliAction u (basisVec x)) x)=
    (fun x=>φ v*signF (dotBit v.2 u.1)*matrixEntry (add v u) x x):=by
     funext x;rw[pauliAction_mul];unfold basisVec;rw[pauliAction_basis];grind
   rw[hh,sumOn_mul_left]
   rfl
 rw[he]
 have hterm:sumOn (elems (On L S)) (fun v=>φ v*signF (dotBit v.2 u.1)*tracePauli S (add v u))=
   sumOn (elems (On L S)) (fun v=>if v=u then φ v*signF (dotBit v.2 u.1)*(2:F)^maskCount S else 0):=by
   apply sumOn_congr
   intro v hv
   have hS:Supported S (add v u):=supported_add S v u ((mem_elems _ _).mp hv).2 hu
   rw[tracePauli_supported S _ hS h2]
   simp only[add_eq_zero]
   split <;> grind
 rw[hterm]
 have hn:=pow_two_nonzero h2 (maskCount S)
 by_cases h:L u
 · rw[if_pos h,sumOn_delta _ (elems_nodup _) u ((mem_elems _ _).mpr ⟨h,hu⟩)]
   grind
 · rw[if_neg h]
   have hz:sumOn (elems (On L S)) (fun v=>if v=u then φ v*signF (dotBit v.2 u.1)*(2:F)^maskCount S else 0)=sumOn (elems (On L S)) (fun _=>0):=by
     apply sumOn_congr
     intro v hv
     have hn:v≠u:=by intro he;subst v;exact h ((mem_elems _ _).mp hv).1
     rw[if_neg hn]
   rw[hz,sumOn_zero];grind
theorem physical_hermitian_moment (L:Label n→Prop)(S:Mask n)(φ:Label n→F)(hφ:PhaseLaw L φ)(I:F)(hI:I*I= -1)
 (u:Label n)(hu:Supported S u)(h2:(2:F)≠0):
 hermitianMoment L S φ I u=(open Classical in if L u then signF (phaseSign φ I u) else 0):=by
 classical
 unfold hermitianMoment
 rw[raw_moment_formula L S φ u hu h2]
 by_cases h:L u
 · rw[if_pos h,if_pos h,phaseSign_correct L φ hφ I hI u h]
   have he:=label_phase_square I hI u
   cases hc:dotBit u.2 u.1 <;> unfold signF at he ⊢ <;> grind
 · rw[if_neg h,if_neg h];grind
end Physical
#print axioms physical_hermitian_moment
#print axioms physical_axis_character
#print axioms phaseSign_correct
#print axioms actual_axis_character
end R45HermitianSign

