import R141Polar
namespace R141Packing
open Lean.Grind R141Polar
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
noncomputable def indicator {Ω:Type}(S:Ω→Prop)(x:Ω):K:= @ite K (S x) (Classical.propDecidable _) 1 0
structure Volume (Ω:Type)(K:Type)[Field K][LE K] extends R141Admissible.Domain Ω K where
 I:(Ω→K)→K
 linear_add:∀f g,valid f→valid g→I (fun x=>f x+g x)=I f+I g
 linear_scale:∀a f,valid f→I (fun x=>a*f x)=a*I f
 monotone:∀f g,valid f→valid g→(∀x,f x≤g x)→I f≤I g
noncomputable def vol {Ω:Type}(P:Volume Ω K)(S:Ω→Prop):K:=P.I (indicator S)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem I_zero {Ω:Type}(P:Volume Ω K):P.I (fun _=>0)=0:=by
 have h:=P.linear_scale 0 (fun _=>0) (P.const 0)
 have he:(fun _:Ω=>(0:K)*0)=(fun _=>0):=by funext ω;grind
 rw[he] at h;grind
theorem ind_pos {Ω:Type}(S:Ω→Prop)(x:Ω):0≤(indicator S x:K):=by
 unfold indicator;split <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_eq_one {Ω:Type}(S:Ω→Prop)(x:Ω)(h:S x):indicator (K:=K) S x=1:=by unfold indicator;rw[if_pos h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ind_eq_zero {Ω:Type}(S:Ω→Prop)(x:Ω)(h:¬S x):indicator (K:=K) S x=0:=by unfold indicator;rw[if_neg h]
theorem vol_nonneg {Ω:Type}(P:Volume Ω K)(S:Ω→Prop)(hS:P.valid (indicator S)):0≤vol P S:=by
 have hh:=P.monotone (fun _=>0) _ (P.const 0) hS (fun ω=>ind_pos S ω)
 rwa[I_zero P] at hh
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_zero (n:Nat):sumV (fun _:Fin n=>(0:K))=0:=by induction n with |zero=>rfl |succ n ih=>simp[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_const (a:K)(n:Nat):sumV (fun _:Fin n=>a)=(n:K)*a:=by
 induction n with
 | zero=>simp[sumV];grind
 | succ n ih=>simp only[sumV,ih];grind
theorem sum_le {n:Nat}(f g:V (K:=K) n)(h:∀i,f i≤g i):sumV f≤sumV g:=by
 induction n with
 | zero=>simp[sumV]
 | succ n ih=>
   simp only[sumV]
   have h1:=ih (fun i=>f i.castSucc) (fun i=>g i.castSucc) (fun i=>h i.castSucc)
   have h2:=h (Fin.last n)
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_sum_valid {Ω:Type}(P:R141Admissible.Domain Ω K){n:Nat}(f:Fin n→Ω→K)
 (hf:∀i,P.valid (f i)):P.valid (fun ω=>sumV (fun i=>f i ω)):=by
 induction n with
 | zero=>exact P.const 0
 | succ n ih=>exact P.add _ _ (ih (fun i=>f i.castSucc) (fun i=>hf i.castSucc)) (hf _)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finite_sum_integral {Ω:Type}(P:Volume Ω K){n:Nat}(f:Fin n→Ω→K)
 (hf:∀i,P.valid (f i)):
 P.I (fun ω=>sumV (fun i=>f i ω))=sumV (fun i=>P.I (f i)):=by
 induction n with
 | zero=>simp only[sumV];exact I_zero P
 | succ n ih=>
   simp only[sumV]
   rw[P.linear_add _ _ (finite_sum_valid P.toDomain _ (fun i=>hf i.castSucc)) (hf _),ih]
   exact fun i=>hf i.castSucc
theorem sum_ind_disjoint {Ω:Type}{n:Nat}(S:Fin n→Ω→Prop)(B:Ω→Prop)(x:Ω)
 (hsub:∀i,S i x→B x)(hdis:∀i j,i≠j→S i x→¬S j x):
 sumV (fun i=>indicator (K:=K) (S i) x)≤indicator B x:=by
 classical
 induction n with
 | zero=>simp only[sumV];exact ind_pos B x
 | succ n ih=>
   simp only[sumV]
   by_cases hl:S (Fin.last n) x
   · have hzero:∀i:Fin n,¬S i.castSucc x:=by
       intro i hi
       exact hdis i.castSucc (Fin.last n) (by intro he;have hh:=congrArg (fun t:Fin (n+1)=>t.val) he; simp at hh;have hi:=i.isLt;omega) hi hl
     have he:(fun i:Fin n=>indicator (K:=K) (S i.castSucc) x)=fun _=>0:=by funext i;exact ind_eq_zero _ _ (hzero i)
     rw[he,sum_zero,ind_eq_one _ _ hl,ind_eq_one _ _ (hsub _ hl)]
     grind
   · rw[ind_eq_zero _ _ hl]
     have hh:=ih (fun i=>S i.castSucc) (fun i=>hsub i.castSucc)
       (fun i j hn hi=>hdis i.castSucc j.castSucc (by intro he;exact hn (Fin.castSucc_inj.mp he)) hi)
     grind
noncomputable def countSet {Ω:Type}{n:Nat}(S:Fin n→Ω→Prop)(x:Ω):K:=sumV (fun i=>indicator (K:=K) (S i) x)
theorem disjoint_selected_bound {Ω X:Type}{n:Nat}(P:Volume Ω K)
 (part:Fin n→Ω→Prop)(E:Fin n→X→Prop)(x:X)(B:Ω→Prop)
 (hpart:∀i,P.valid (indicator (part i)))(hB:P.valid (indicator B))
 (hsub:∀i y,E i x→part i y→B y)
 (hdis:∀i j y,i≠j→part i y→¬part j y)
 (l:K)(hl:∀i,l≤vol P (part i)):
 l*countSet (K:=K) E x≤vol P B:=by
 let F:Fin n→Ω→K:=fun i y=>indicator (K:=K) (E i) x * indicator (part i) y
 have hF:∀i,P.valid (F i):=fun i=>P.scale _ _ (hpart i)
 have he:∀y,sumV (fun i=>F i y)≤indicator B y:=by
   intro y
   have heq:(fun i=>F i y)=(fun i=>indicator (K:=K) (fun t=>E i x∧part i t) y):=by
     funext i;unfold F indicator
     classical
     by_cases h1:E i x <;> by_cases h2:part i y <;> simp[h1,h2] <;> grind
   rw[heq]
   exact sum_ind_disjoint _ B y (fun i hi=>hsub i y hi.1 hi.2) (fun i j hn hi hj=>hdis i j y hn hi.2 hj.2)
 have hh:=P.monotone _ _ (finite_sum_valid P.toDomain F hF) hB he
 rw[finite_sum_integral P F hF] at hh
 have hI:(fun i=>P.I (F i))=(fun i=>indicator (K:=K) (E i) x*vol P (part i)):=by
   funext i;unfold F vol;exact P.linear_scale _ _ (hpart i)
 rw[hI] at hh
 have hlo:=sum_le (fun i=>l*indicator (K:=K) (E i) x)
    (fun i=>indicator (K:=K) (E i) x*vol P (part i)) (fun i=>by
       have h:=OrderedRing.mul_le_mul_of_nonneg_left (hl i) (ind_pos (E i) x)
       grind)
 rw[sumV_scale] at hlo
 unfold countSet vol
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem count_zero {Ω:Type}{n:Nat}(E:Fin n→Ω→Prop)(x:Ω)(h:∀i,¬E i x):countSet (K:=K) E x=0:=by
 unfold countSet
 have he:(fun i=>indicator (K:=K) (E i) x)=fun _=>0:=by funext i;exact ind_eq_zero _ _ (h i)
 rw[he,sum_zero]
theorem count_nonnegative {Ω:Type}{n:Nat}(E:Fin n→Ω→Prop)(x:Ω):0≤countSet (K:=K) E x:=by
 unfold countSet
 have hh:=sum_le (fun _:Fin n=>(0:K)) (fun i=>indicator (K:=K) (E i) x) (fun i=>ind_pos (E i) x)
 rwa[sum_zero] at hh
theorem integrated_multiplicity {Ω:Type}{n:Nat}(P:Volume Ω K)(E:Fin n→Ω→Prop)(W:Ω→Prop)
 (hE:∀i,P.valid (indicator (E i)))(hW:P.valid (indicator W))
 (hsub:∀i x,E i x→W x)(B l:K)(_hB:0≤B)
 (hoverlap:∀x,countSet (K:=K) E x≤B)(hl:∀i,l≤vol P (E i)):
 (n:K)*l≤B*vol P W:=by
 have hp:∀x,countSet (K:=K) E x≤B*indicator W x:=by
   intro x
   classical
   by_cases hw:W x
   · rw[ind_eq_one _ _ hw];have hh:=hoverlap x;grind
   · have hz:=count_zero (K:=K) E x (fun i hi=>hw (hsub i x hi))
     rw[hz,ind_eq_zero _ _ hw];grind
 have hh:=P.monotone (countSet E) _ (finite_sum_valid P.toDomain (fun i=>indicator (E i)) hE) (P.scale B _ hW) hp
 unfold countSet at hh
 rw[finite_sum_integral P _ hE,P.linear_scale _ _ hW] at hh
 have hl2:=sum_le (fun _:Fin n=>l) (fun i=>vol P (E i)) hl
 rw[sum_const] at hl2
 unfold vol at hl2 ⊢
 grind
end R141Packing
#print axioms R141Packing.I_zero
#print axioms R141Packing.ind_pos
#print axioms R141Packing.ind_eq_one
#print axioms R141Packing.ind_eq_zero
#print axioms R141Packing.vol_nonneg
#print axioms R141Packing.sum_zero
#print axioms R141Packing.sum_const
#print axioms R141Packing.sum_le
#print axioms R141Packing.finite_sum_valid
#print axioms R141Packing.finite_sum_integral
#print axioms R141Packing.sum_ind_disjoint
#print axioms R141Packing.disjoint_selected_bound
#print axioms R141Packing.count_zero
#print axioms R141Packing.count_nonnegative
#print axioms R141Packing.integrated_multiplicity
