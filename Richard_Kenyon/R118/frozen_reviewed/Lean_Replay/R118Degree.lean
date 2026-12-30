import R118Elimination
namespace R118Degree
open Lean.Grind R04PauliOperator R118Elimination
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
abbrev PolyCoeff (F:Type):=Nat→F
def onePoly : PolyCoeff F:=fun i=>if i=0 then 1 else 0
def shiftPoly (p:PolyCoeff F):PolyCoeff F
 | 0=>0
 | i+1=>p i
def mulRoot (a:F)(p:PolyCoeff F):PolyCoeff F:=fun i=>shiftPoly p i-a*p i
def rootPoly (roots:List F):PolyCoeff F:=
 match roots with | []=>onePoly | a::as=>mulRoot a (rootPoly as)
def degreeBound (p:PolyCoeff F)(d:Nat):Prop:=∀i,d<i→p i=0
def exactDegree (p:PolyCoeff F)(d:Nat):Prop:=degreeBound p d∧p d≠0
theorem root_poly_bound (roots:List F):degreeBound (rootPoly roots) roots.length:=by
 induction roots with
 | nil=>intro i hi;unfold rootPoly onePoly;rw[if_neg (by omega)]
 | cons a as ih=>
   intro i hi
   unfold rootPoly mulRoot
   cases i with
   | zero=>simp at hi
   | succ i=>
     have h1:as.length<i:=by simp at hi;omega
     have h2:as.length<i+1:=by omega
     rw[shiftPoly,ih i h1,ih (i+1) h2];grind
theorem root_poly_monic (roots:List F):rootPoly roots roots.length=1:=by
 induction roots with
 | nil=>rfl
 | cons a as ih=>
   change rootPoly as as.length-a*rootPoly as (as.length+1)=1
   rw[ih,root_poly_bound as _ (by omega)];grind
theorem root_poly_exact (roots:List F):exactDegree (rootPoly roots) roots.length:=⟨root_poly_bound roots,by rw[root_poly_monic];grind⟩
theorem root_poly_second (roots:List F)(h:0<roots.length):rootPoly roots (roots.length-1)= -(sumOn roots id):=by
 induction roots with
 | nil=>simp at h
 | cons a as ih=>
   cases ha:as.length with
   | zero=>
     have hz:as=[]:=List.length_eq_zero_iff.mp ha
     subst as
     change (0:F)-a*1= -(a+0)
     grind
   | succ m=>
     have hp:0<as.length:=by omega
     have hidx:((a::as).length-1)=m+1:=by simp[ha]
     rw[hidx]
     change rootPoly as m-a*rootPoly as (m+1)= -(a+sumOn as id)
     have h1:=ih hp
     have h2:=root_poly_monic as
     rw[ha] at h1 h2
     have he:m+1-1=m:=by omega
     rw[he] at h1
     rw[h1,h2]
     grind
def evalPoly (p:PolyCoeff F)(d:Nat)(x:F):F:=pre (fun i=>p i*x^i) (d+1)
theorem eval_shift (p:PolyCoeff F)(d:Nat)(x:F):
 evalPoly (shiftPoly p) (d+1) x=x*evalPoly p d x:=by
 unfold evalPoly
 have he:∀m:Nat,pre (fun i=>shiftPoly p i*x^i) (m+1)=x*pre (fun i=>p i*x^i) m:=by
   intro m;induction m with
   | zero=>change (0:F)+0*x^0=x*0;grind
   | succ m ih=>
     rw[prefix_succ,ih,prefix_succ,shiftPoly,Semiring.pow_succ]
     grind
 exact he (d+1)
theorem eval_degree_extend (p:PolyCoeff F)(d:Nat)(x:F)(h:degreeBound p d):
 evalPoly p (d+1) x=evalPoly p d x:=by
 unfold evalPoly
 rw[prefix_succ,h (d+1) (by omega)];grind
theorem eval_mulRoot (a:F)(p:PolyCoeff F)(d:Nat)(x:F)(h:degreeBound p d):
 evalPoly (mulRoot a p) (d+1) x=(x-a)*evalPoly p d x:=by
 unfold evalPoly mulRoot
 have he:(fun i=>(shiftPoly p i-a*p i)*x^i)=(fun i=>shiftPoly p i*x^i-a*(p i*x^i)):=by funext i;grind
 rw[he,prefix_sub,prefix_scale]
 change evalPoly (shiftPoly p) (d+1) x-a*evalPoly p (d+1) x=_
 rw[eval_shift,eval_degree_extend p d x h];change x*evalPoly p d x-a*evalPoly p d x=(x-a)*evalPoly p d x;grind
def prodList (l:List F):F:=match l with | []=>1 | a::as=>a*prodList as
theorem eval_rootPoly (roots:List F)(x:F):evalPoly (rootPoly roots) roots.length x=prodList (roots.map (fun a=>x-a)):=by
 induction roots with
 | nil=>change (0:F)+1*x^0=1;rw[Semiring.pow_zero];grind
 | cons a as ih=>
   change evalPoly (mulRoot a (rootPoly as)) (as.length+1) x=(x-a)*prodList (as.map (fun a=>x-a))
   rw[eval_mulRoot _ _ _ _ (root_poly_bound as),ih]
theorem prod_prefix_range (a:Nat→F)(m:Nat):productPrefix a m=prodList ((List.range m).map a):=by
 induction m with
 | zero=>rfl
 | succ m ih=>
   rw[productPrefix,ih,List.range_succ,List.map_append,List.map_cons,List.map_nil]
   have h:∀l:List F,prodList (l++[a m])=prodList l*a m:=by
     intro l;induction l with
     | nil=>simp[prodList];grind
     | cons x xs ih=>rw[List.cons_append,prodList,prodList,ih];grind
   rw[h]
def PR (R C:Nat→F)(m:Nat):List F:=(List.range m).map (fun i=>delta R C (i+1))
def QR (R C:Nat→F)(m:Nat):List F:=(List.range m).map (fun i=>delta R C i+R i)
def PP (R C:Nat→F)(m:Nat):PolyCoeff F:=rootPoly (PR R C m)
def QQ (R C:Nat→F)(m:Nat):PolyCoeff F:=rootPoly (QR R C m)
def DD (R C:Nat→F)(m:Nat):PolyCoeff F:=fun i=>PP R C m i-QQ R C m i
def NN (R C:Nat→F)(m:Nat):PolyCoeff F:=fun i=>PP R C m i-shiftPoly (DD R C m) i
theorem roots_length_P (R C:Nat→F)(m:Nat):(PR R C m).length=m:=by unfold PR;simp
theorem roots_length_Q (R C:Nat→F)(m:Nat):(QR R C m).length=m:=by unfold QR;simp
theorem PP_bound (R C:Nat→F)(m:Nat):degreeBound (PP R C m) m:=by
 have h:=root_poly_bound (PR R C m)
 rw[roots_length_P] at h
 exact h
theorem QQ_bound (R C:Nat→F)(m:Nat):degreeBound (QQ R C m) m:=by
 have h:=root_poly_bound (QR R C m)
 rw[roots_length_Q] at h
 exact h
theorem PP_monic (R C:Nat→F)(m:Nat):PP R C m m=1:=by
 have h:=root_poly_monic (PR R C m)
 rw[roots_length_P] at h
 exact h
theorem QQ_monic (R C:Nat→F)(m:Nat):QQ R C m m=1:=by
 have h:=root_poly_monic (QR R C m)
 rw[roots_length_Q] at h
 exact h
theorem PR_QR_sum_diff (R C:Nat→F)(m:Nat)(hR:pre R m=1)(hC:pre C m=1):
 sumOn (QR R C m) id-sumOn (PR R C m) id=1:=by
 unfold QR PR
 rw[sumOn_map,sumOn_map]
 change sumOn (List.range m) (fun i=>delta R C i+R i)-sumOn (List.range m) (fun i=>delta R C (i+1))=1
 rw[sumOn_add]
 have he:sumOn (List.range m) (fun i=>delta R C (i+1))-sumOn (List.range m) (fun i=>delta R C i)=delta R C m-delta R C 0:=by
   rw[←prefix_range,←prefix_range]
   exact (prefix_sub (fun i=>delta R C (i+1)) (fun i=>delta R C i) m).symm.trans (prefix_diff (delta R C) m)
 have hz:delta R C m=0:=by unfold delta;rw[hR,hC];grind
 have hz0:delta R C 0=0:=by unfold delta pre;grind
 rw[hz,hz0] at he
 rw[←prefix_range R m,hR]
 grind
theorem DD_degree_bound (R C:Nat→F)(m:Nat)(hm:0<m):degreeBound (DD R C m) (m-1):=by
 intro i hi
 unfold DD
 by_cases he:i=m
 · subst i;rw[PP_monic,QQ_monic];grind
 · have hgt:m<i:=by omega
   rw[PP_bound R C m i hgt,QQ_bound R C m i hgt];grind
theorem DD_leading (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1):
 DD R C m (m-1)=1:=by
 have hP:=root_poly_second (PR R C m) (by rw[roots_length_P];exact hm)
 have hQ:=root_poly_second (QR R C m) (by rw[roots_length_Q];exact hm)
 rw[roots_length_P] at hP
 rw[roots_length_Q] at hQ
 unfold DD PP QQ
 rw[hP,hQ]
 have he:=PR_QR_sum_diff R C m hR hC
 grind
theorem DD_exact_degree (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1):exactDegree (DD R C m) (m-1):=
 ⟨DD_degree_bound R C m hm,by rw[DD_leading R C m hm hR hC];grind⟩
theorem NN_degree_bound (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1):degreeBound (NN R C m) (m-1):=by
 intro i hi
 unfold NN
 by_cases he:i=m
 · subst i
   have he':m=(m-1)+1:=by omega
   rw[PP_monic]
   have hh:shiftPoly (DD R C m) m=DD R C m (m-1):=by
     cases m with
     | zero=>omega
     | succ m=>rfl
   rw[hh,DD_leading R C m hm hR hC];grind
 · have hgt:m<i:=by omega
   rw[PP_bound R C m i hgt]
   cases i with
   | zero=>omega
   | succ i=>
     rw[shiftPoly,DD_degree_bound R C m hm i (by omega)];grind
theorem PP_eval (R C:Nat→F)(m:Nat)(k:F):evalPoly (PP R C m) m k=Pval R C m k:=by
 have h:=eval_rootPoly (PR R C m) k
 rw[roots_length_P] at h
 unfold PP Pval PR at *
 rw[h,prod_prefix_range,List.map_map]
 rfl
theorem QQ_eval (R C:Nat→F)(m:Nat)(k:F):evalPoly (QQ R C m) m k=Qval R C m k:=by
 have h:=eval_rootPoly (QR R C m) k
 rw[roots_length_Q] at h
 unfold QQ Qval QR at *
 rw[h,prod_prefix_range,List.map_map]
 apply congrArg prodList
 apply List.map_congr_left
 intro a _
 change k-(delta R C a+R a)=k-delta R C a-R a
 grind
theorem eval_sub (p q:PolyCoeff F)(d:Nat)(x:F):
 evalPoly (fun i=>p i-q i) d x=evalPoly p d x-evalPoly q d x:=by
 unfold evalPoly
 have he:(fun i=>(p i-q i)*x^i)=(fun i=>p i*x^i-q i*x^i):=by funext i;grind
 rw[he,prefix_sub]
theorem DD_eval (R C:Nat→F)(m:Nat)(hm:0<m)(k:F):
 evalPoly (DD R C m) (m-1) k=Pval R C m k-Qval R C m k:=by
 have h:=eval_degree_extend (DD R C m) (m-1) k (DD_degree_bound R C m hm)
 have he:m-1+1=m:=by omega
 rw[he] at h
 rw[←h]
 unfold DD
 rw[eval_sub,PP_eval,QQ_eval]
theorem NN_eval (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1)(k:F):
 evalPoly (NN R C m) (m-1) k=Pval R C m k-k*(Pval R C m k-Qval R C m k):=by
 have he:m-1+1=m:=by omega
 have h:=eval_degree_extend (NN R C m) (m-1) k (NN_degree_bound R C m hm hR hC)
 rw[he] at h
 rw[←h]
 unfold NN
 rw[eval_sub,PP_eval]
 have hs:=eval_shift (DD R C m) (m-1) k
 rw[he] at hs
 rw[hs,DD_eval R C m hm]
theorem reduced_rational_degree (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1)
 (hNo:∀k,¬(Pval R C m k=0∧Qval R C m k=0)):
 exactDegree (DD R C m) (m-1)∧degreeBound (NN R C m) (m-1)∧
 (∀k,¬(evalPoly (DD R C m) (m-1) k=0∧evalPoly (NN R C m) (m-1) k=0)):=by
 refine ⟨DD_exact_degree R C m hm hR hC,NN_degree_bound R C m hm hR hC,?_⟩
 intro k h
 have hd:=h.1
 have hn:=h.2
 rw[DD_eval R C m hm k] at hd
 rw[NN_eval R C m hm hR hC k] at hn
 exact hNo k ⟨by grind,by grind⟩
theorem uniform_delta_zero (a:F)(i:Nat):delta (fun _=>a) (fun _=>a) i=0:=by unfold delta;grind
theorem prod_prefix_const (a:F)(m:Nat):productPrefix (fun _=>a) m=a^m:=by
 induction m with
 | zero=>rw[Semiring.pow_zero];rfl
 | succ m ih=>rw[productPrefix,ih,Semiring.pow_succ]
theorem uniform_P (a k:F)(m:Nat):Pval (fun _=>a) (fun _=>a) m k=k^m:=by
 unfold Pval
 have he:(fun i=>k-delta (fun _=>a) (fun _=>a) (i+1))=(fun _=>k):=by funext i;rw[uniform_delta_zero];grind
 rw[he,prod_prefix_const]
theorem uniform_Q (a k:F)(m:Nat):Qval (fun _=>a) (fun _=>a) m k=(k-a)^m:=by
 unfold Qval
 have he:(fun i=>k-delta (fun _=>a) (fun _=>a) i-a)=(fun _=>k-a):=by funext i;rw[uniform_delta_zero];grind
 rw[he,prod_prefix_const]
theorem field_pow_nonzero (x:F)(h:x≠0)(m:Nat):x^m≠0:=by
 induction m with
 | zero=>rw[Semiring.pow_zero];grind
 | succ m ih=>
   rw[Semiring.pow_succ]
   intro hz
   have hh:=congrArg (fun z=>z*x⁻¹) hz;grind
theorem uniform_no_common_roots (a:F)(ha:a≠0)(m:Nat):∀k,¬(Pval (fun _=>a) (fun _=>a) m k=0∧Qval (fun _=>a) (fun _=>a) m k=0):=by
 intro k h
 have hp:=h.1
 have hq:=h.2
 rw[uniform_P] at hp
 rw[uniform_Q] at hq
 have hk:k=0:=by
   apply Classical.byContradiction
   intro hn;exact field_pow_nonzero k hn m hp
 have hka:k-a=0:=by
   apply Classical.byContradiction
   intro hn;exact field_pow_nonzero (k-a) hn m hq
 exact ha (by grind)
theorem uniform_pre (a:F)(m:Nat):pre (fun _=>a) m=(m:F)*a:=by
 induction m with
 | zero=>change (0:F)=((0:Nat):F)*a;rw[Semiring.natCast_zero];grind
 | succ m ih=>rw[prefix_succ,ih,Semiring.natCast_succ];grind
theorem uniform_degree_exact (m:Nat)(hm:0<m)(hcast:(m:F)≠0):
 exactDegree (DD (fun _=>1/(m:F)) (fun _=>1/(m:F)) m) (m-1)∧
 degreeBound (NN (fun _=>1/(m:F)) (fun _=>1/(m:F)) m) (m-1)∧
 (∀k,¬(evalPoly (DD (fun _=>1/(m:F)) (fun _=>1/(m:F)) m) (m-1) k=0∧
   evalPoly (NN (fun _=>1/(m:F)) (fun _=>1/(m:F)) m) (m-1) k=0)):=by
 have ha:(1/(m:F))≠0:=by grind
 have hpre:pre (fun _=>1/(m:F)) m=1:=by rw[uniform_pre];grind
 exact reduced_rational_degree _ _ m hm hpre hpre (uniform_no_common_roots _ ha m)
theorem prodList_zero_has_member (l:List F)(h:prodList l=0):0∈l:=by
 induction l with
 | nil=>change (1:F)=0 at h;grind
 | cons a as ih=>
   by_cases ha:a=0
   · subst a;simp
   · change a*prodList as=0 at h
     have hz:prodList as=0:=by
       have hh:=congrArg (fun x=>x*a⁻¹) h;grind
     exact List.mem_cons.mpr (Or.inr (ih hz))
theorem P_zero_root (R C:Nat→F)(m:Nat)(k:F)(h:Pval R C m k=0):
 ∃i,i<m∧k=delta R C (i+1):=by
 unfold Pval at h
 rw[prod_prefix_range] at h
 obtain ⟨i,hi,he⟩:=List.mem_map.mp (prodList_zero_has_member _ h)
 exact ⟨i,List.mem_range.mp hi,by grind⟩
theorem Q_zero_root (R C:Nat→F)(m:Nat)(k:F)(h:Qval R C m k=0):
 ∃i,i<m∧k=delta R C i+R i:=by
 unfold Qval at h
 rw[prod_prefix_range] at h
 obtain ⟨i,hi,he⟩:=List.mem_map.mp (prodList_zero_has_member _ h)
 exact ⟨i,List.mem_range.mp hi,by grind⟩
theorem explicit_no_collision_coprime (R C:Nat→F)(m:Nat)
 (h:∀i j,i<m→j<m→delta R C (i+1)≠delta R C j+R j):
 ∀k,¬(Pval R C m k=0∧Qval R C m k=0):=by
 intro k hz
 obtain ⟨i,hi,he⟩:=P_zero_root R C m k hz.1
 obtain ⟨j,hj,hf⟩:=Q_zero_root R C m k hz.2
 exact h i j hi hj (he.symm.trans hf)
theorem generic_degree_on_explicit_open (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1)
 (h:∀i j,i<m→j<m→delta R C (i+1)≠delta R C j+R j):
 exactDegree (DD R C m) (m-1)∧degreeBound (NN R C m) (m-1)∧
 (∀k,¬(evalPoly (DD R C m) (m-1) k=0∧evalPoly (NN R C m) (m-1) k=0)):=
 reduced_rational_degree R C m hm hR hC (explicit_no_collision_coprime R C m h)
theorem uniform_on_explicit_open (m:Nat)(hcast:(m:F)≠0):∀i j,i<m→j<m→
 delta (fun _=>1/(m:F)) (fun _=>1/(m:F)) (i+1)≠delta (fun _=>1/(m:F)) (fun _=>1/(m:F)) j+1/(m:F):=by
 intro i j hi hj
 rw[uniform_delta_zero,uniform_delta_zero]
 grind
def targetPoly (R C:Nat→F)(m:Nat)(T:F):PolyCoeff F:=fun i=>NN R C m i-T*DD R C m i
theorem target_degree_exact (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1)
 (T:F)(hT:T≠NN R C m (m-1)):
 exactDegree (targetPoly R C m T) (m-1):=by
 constructor
 · intro i hi;unfold targetPoly;rw[NN_degree_bound R C m hm hR hC i hi,DD_degree_bound R C m hm i hi];grind
 · unfold targetPoly;rw[DD_leading R C m hm hR hC];grind
theorem target_eval (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1)(T k:F):
 evalPoly (targetPoly R C m T) (m-1) k=
 Pval R C m k-(k+T)*(Pval R C m k-Qval R C m k):=by
 unfold targetPoly evalPoly
 have he:(fun i=>(NN R C m i-T*DD R C m i)*k^i)=(fun i=>NN R C m i*k^i-T*(DD R C m i*k^i)):=by funext i;grind
 rw[he,prefix_sub,prefix_scale]
 change evalPoly (NN R C m) (m-1) k-T*evalPoly (DD R C m) (m-1) k=_
 rw[NN_eval R C m hm hR hC,DD_eval R C m hm]
 grind
theorem target_root_iff (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1)(T k:F)
 (hD:Pval R C m k-Qval R C m k≠0):
 evalPoly (targetPoly R C m T) (m-1) k=0↔T=Pval R C m k/(Pval R C m k-Qval R C m k)-k:=by
 rw[target_eval R C m hm hR hC T k]
 constructor <;> intro h <;> grind
theorem no_denominator_root (R C:Nat→F)(m:Nat)(hm:0<m)(hR:pre R m=1)(hC:pre C m=1)(T k:F)
 (hNo:∀x,¬(Pval R C m x=0∧Qval R C m x=0))(hRoot:evalPoly (targetPoly R C m T) (m-1) k=0):
 Pval R C m k-Qval R C m k≠0:=by
 rw[target_eval R C m hm hR hC T k] at hRoot
 intro hD
 exact hNo k ⟨by grind,by grind⟩
#print axioms target_degree_exact
#print axioms target_root_iff
#print axioms generic_degree_on_explicit_open
#print axioms uniform_degree_exact
#print axioms reduced_rational_degree
#print axioms DD_exact_degree
#print axioms NN_degree_bound
end R118Degree

