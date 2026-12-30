import R45NormalForm
namespace R45AxisFourier
open Lean.Grind SyncPauli R04CSS R04Finite R04Rank R04SupportRank R04OrthogonalRank R04EntropyRank R04PauliOperator R45NormalForm
def fullMask (n:Nat):Mask n:=fun _=>true
def BitSubspace (C:Vec n→Prop):Prop:=C zvec∧∀a b,C a→C b→C (vxor a b)
noncomputable def bitsOf (C:Vec n→Prop):List (Vec n):=open Classical in (allVec n).filter (fun a=>decide (C a))
theorem bits_mem (C:Vec n→Prop)(a:Vec n):a∈bitsOf C↔C a:=by
 classical
 unfold bitsOf;rw[List.mem_filter,decide_eq_true_eq];exact ⟨fun h=>h.2,fun h=>⟨allVec_mem a,h⟩⟩
theorem bits_nodup (C:Vec n→Prop):(bitsOf C).Nodup:=by
 classical
 exact List.Pairwise.filter _ (allVec_nodup n)
theorem bits_translate (C:Vec n→Prop)(hC:BitSubspace C)(a:Vec n)(ha:C a):((bitsOf C).map (fun x=>vxor x a)).Perm (bitsOf C):=by
 apply (List.perm_ext_iff_of_nodup (nodup_map_of_injective _ _ (bits_nodup C) (fun x y _ _ h=>by
  have he:=congrArg (fun z=>vxor z a) h;rw[vxor_cancel,vxor_cancel] at he;exact he)) (bits_nodup C)).mpr
 intro x
 rw[List.mem_map,bits_mem]
 constructor
 · rintro ⟨y,hy,rfl⟩;exact hC.2 y a ((bits_mem C y).mp hy) ha
 · intro hx;exact ⟨vxor x a,(bits_mem C _).mpr (hC.2 x a hx ha),vxor_cancel x a⟩
def AxisLabel (a:Fin n→Axis)(b:Vec n):Label n:=(fun i=>b i&&(a i).1,fun i=>b i&&(a i).2)
theorem axis_label_zero (a:Fin n→Axis):AxisLabel a zvec=zero:=by
 apply label_ext <;> intro i <;> rfl
theorem axis_label_add (a:Fin n→Axis)(b c:Vec n):AxisLabel a (vxor b c)=add (AxisLabel a b) (AxisLabel a c):=by
 apply label_ext
 · intro i;change ((b i != c i)&&(a i).1)=((b i&&(a i).1) != (c i&&(a i).1));cases b i <;> cases c i <;> cases (a i).1 <;> rfl
 · intro i;change ((b i != c i)&&(a i).2)=((b i&&(a i).2) != (c i&&(a i).2));cases b i <;> cases c i <;> cases (a i).2 <;> rfl
def axisRestriction (L:Label n→Prop)(a:Fin n→Axis)(b:Vec n):Prop:=L (AxisLabel a b)
theorem axis_restriction_subspace (L:Label n→Prop)(hL:Subspace L)(a:Fin n→Axis):BitSubspace (axisRestriction L a):=by
 constructor
 · unfold axisRestriction;rw[axis_label_zero];exact hL.1
 · intro b c hb hc
   unfold axisRestriction at *
   rw[axis_label_add]
   exact hL.2 _ _ hb hc
def SignCharacter (C:Vec n→Prop)(χ:Vec n→Bool):Prop:=χ zvec=false∧∀a b,C a→C b→χ (vxor a b) = (χ a != χ b)
section Field
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
theorem full_support (v:Vec n):supportedVec (fullMask n) v:=by intro i h;contradiction
theorem all_full_perm (n:Nat): (listSupportedVec (fullMask n)).Perm (allVec n):=by
 apply (List.perm_ext_iff_of_nodup (listSupportedVec_nodup _) (allVec_nodup n)).mpr
 intro v;rw[listSupportedVec_mem];exact ⟨fun _=>allVec_mem _,fun _=>full_support v⟩
theorem walsh_orthogonality (u:Vec n)(h2:(2:F)≠0):
 sumOn (allVec n) (fun t=>signF (F:=F) (dotBit t u))=(open Classical in if u=zvec then (2:F)^n else 0):=by
 classical
 by_cases h:u=zvec
 · rw[if_pos h,h]
   have he:(fun t:Vec n=>signF (F:=F) (dotBit t zvec))=(fun _=>1):=by funext t;rw[dotBit_symm,dotBit_zero];rfl
   rw[he,sumOn_const,allVec_length,natCast_pow_two];grind
 · rw[if_neg h]
   have hex:∃i,u i=true:=by
     apply Classical.byContradiction
     intro hn;apply h;funext i
     cases hi:u i
     · rfl
     · exact False.elim (hn ⟨i,hi⟩)
   obtain ⟨i,hi⟩:=hex
   rw[←sumOn_perm _ _ (all_full_perm n)]
   have he:(fun t:Vec n=>signF (F:=F) (dotBit t u))=(fun t=>signF (dotBit u t)):=by funext t;rw[dotBit_symm]
   rw[he]
   exact dot_sign_cancellation (fullMask n) u h2 i rfl hi
noncomputable def axisProbability (C:Vec n→Prop)(χ:Vec n→Bool)(t:Vec n):F:=
 (1/(2:F)^n)*sumOn (bitsOf C) (fun b=>signF (χ b != dotBit t b))
theorem axis_moment (C:Vec n→Prop)(χ:Vec n→Bool)(a:Vec n)(h2:(2:F)≠0):
 sumOn (allVec n) (fun t=>axisProbability (F:=F) C χ t*signF (dotBit t a))=
 (open Classical in if C a then signF (χ a) else 0):=by
 classical
 unfold axisProbability
 have hm:(fun t:Vec n=>1/(2:F)^n*sumOn (bitsOf C) (fun b=>signF (χ b != dotBit t b))*signF (dotBit t a))=
   (fun t=>1/(2:F)^n*sumOn (bitsOf C) (fun b=>signF (χ b)*signF (dotBit t (vxor b a)))):=by
   funext t
   have he:1/(2:F)^n*sumOn (bitsOf C) (fun b=>signF (χ b != dotBit t b))*signF (dotBit t a)=
      1/(2:F)^n*(sumOn (bitsOf C) (fun b=>signF (χ b != dotBit t b))*signF (dotBit t a)):=by grind
   rw[he,←sumOn_mul_right]
   apply congrArg (fun x=>(1/(2:F)^n)*x)
   apply sumOn_congr
   intro b _
   rw[signF_xor,dotBit_add_right,signF_xor];grind
 rw[hm,sumOn_mul_left,sumOn_swap]
 have he:(fun b:Vec n=>sumOn (allVec n) (fun t=>signF (F:=F) (χ b)*signF (dotBit t (vxor b a))))=
   (fun b=>if b=a then signF (χ b)*(2:F)^n else 0):=by
   funext b
   rw[sumOn_mul_left,walsh_orthogonality _ h2]
   have hk:vxor b a=zvec↔b=a:=by
     constructor
     · intro h;have hh:=congrArg (fun z=>vxor z a) h;rw[vxor_cancel,vxor_comm zvec a,vxor_zero] at hh;exact hh
     · intro h;rw[h,vxor_self]
   by_cases h:b=a <;> simp[h,hk] <;> grind
 rw[he]
 have hn:=pow_two_nonzero h2 n
 by_cases ha:C a
 · rw[if_pos ha,sumOn_delta _ (bits_nodup C) a ((bits_mem C a).mpr ha)]
   grind
 · rw[if_neg ha]
   have hz:sumOn (bitsOf C) (fun b=>if b=a then signF (F:=F) (χ b)*(2:F)^n else 0)=sumOn (bitsOf C) (fun _=>0):=by
     apply sumOn_congr
     intro b hb
     have hne:b≠a:=by intro h;subst b;exact ha ((bits_mem C a).mp hb)
     rw[if_neg hne]
   rw[hz,sumOn_zero];grind
theorem axis_probability_normalized (C:Vec n→Prop)(hC:BitSubspace C)(χ:Vec n→Bool)(hχ:SignCharacter C χ)(h2:(2:F)≠0):
 sumOn (allVec n) (axisProbability (F:=F) C χ)=1:=by
 have h:=axis_moment (F:=F) C χ zvec h2
 have hzero:χ zvec=false:=hχ.1
 rw[if_pos hC.1,hzero] at h
 have he:(fun t:Vec n=>axisProbability (F:=F) C χ t*signF (dotBit t zvec))=axisProbability C χ:=by
   funext t;rw[dotBit_symm,dotBit_zero];unfold signF;grind
 rw[he] at h
 exact h
end Field
section Ordered
variable {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
theorem axis_probability_nonnegative (C:Vec n→Prop)(hC:BitSubspace C)(χ:Vec n→Bool)(hχ:SignCharacter C χ)(t:Vec n):
 0≤axisProbability (F:=F) C χ t:=by
 classical
 unfold axisProbability
 by_cases h:∃a,C a∧(χ a != dotBit t a)=true
 · obtain ⟨a,ha,hb⟩:=h
   have ht:=sumOn_perm _ _ (bits_translate C hC a ha) (fun b=>signF (F:=F) (χ b != dotBit t b))
   rw[sumOn_map] at ht
   have he:sumOn (bitsOf C) ((fun b=>signF (F:=F) (χ b != dotBit t b))∘(fun b=>vxor b a))=
    -(sumOn (bitsOf C) (fun b=>signF (F:=F) (χ b != dotBit t b))) :=by
     rw[←sumOn_neg]
     apply sumOn_congr
     intro b hmem
     change signF (F:=F) (χ (vxor b a) != dotBit t (vxor b a))= -(signF (χ b != dotBit t b))
     rw[hχ.2 b a ((bits_mem C b).mp hmem) ha,dotBit_add_right]
     cases h1:χ b <;> cases h2:χ a <;> cases h3:dotBit t b <;> cases h4:dotBit t a <;> simp_all[signF] <;> grind
   rw[he] at ht
   have hz:sumOn (bitsOf C) (fun b=>signF (F:=F) (χ b != dotBit t b))=0:=by grind
   rw[hz];grind
 · have he:sumOn (bitsOf C) (fun b=>signF (F:=F) (χ b != dotBit t b))=sumOn (bitsOf C) (fun _=>1):=by
     apply sumOn_congr
     intro b hb
     have hzero:(χ b != dotBit t b)=false:=by
       cases hh:(χ b != dotBit t b)
       · rfl
       · exact False.elim (h ⟨b,(bits_mem C b).mp hb,hh⟩)
     rw[hzero];rfl
   rw[he]
   have hs:0≤sumOn (bitsOf C) (fun _=>(1:F)):=by
     induction bitsOf C with
     | nil=>change 0≤(0:F);grind
     | cons a xs ih=>rw[sumOn];grind
   have hbase:0<(2:F):=by grind
   have hpow:∀j:Nat,0<(2:F)^j:=by
     intro j;induction j with
     | zero=>rw[Semiring.pow_zero];grind
     | succ j ih=>rw[Semiring.pow_succ];exact OrderedRing.mul_pos ih hbase
   have hi:0≤((2:F)^n)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by have hp:=hpow n;grind)
   have he:(1/(2:F)^n)=((2:F)^n)⁻¹:=by grind
   rw[he];exact OrderedRing.mul_nonneg hi hs
end Ordered
theorem axis_probability_convex {F:Type}[Field F][LE F][LT F][Std.IsLinearOrder F][Std.LawfulOrderLT F][OrderedRing F]
 (C:Vec n→Prop)(hC:BitSubspace C)(χ:Vec n→Bool)(hχ:SignCharacter C χ)(h2:(2:F)≠0):
 ∃p:Vec n→F,(∀t,0≤p t)∧sumOn (allVec n) p=1∧∀a,
 sumOn (allVec n) (fun t=>p t*signF (dotBit t a))=(open Classical in if C a then signF (χ a) else 0):=
 ⟨axisProbability C χ,axis_probability_nonnegative C hC χ hχ,axis_probability_normalized C hC χ hχ h2,fun a=>axis_moment C χ a h2⟩
#print axioms axis_probability_convex
#print axioms axis_probability_nonnegative
#print axioms axis_moment
end R45AxisFourier

