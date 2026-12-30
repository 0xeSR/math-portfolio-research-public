
import R141PositiveRootsDyadic
import R141PolarVolumeProduct
namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sumV_swap {n m:Nat}(f:Fin n→Fin m→K):
 sumV (fun i=>sumV (f i))=sumV (fun j=>sumV (fun i=>f i j)):=by
 induction n with
 |zero=>
   have he:(fun j:Fin m=>sumV (fun i:Fin 0=>f i j))=(fun _=>0):=by funext j;rfl
   rw[he,sum_zero];rfl
 |succ n ih=>
   simp only[sumV] at ⊢
   rw[ih]
   rw[←sumV_add]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem threshold_sum (B l:Nat)(hl:l≤B):
 sumV (fun k:Fin B=>indicator (K:=K) (fun _:Unit=>k.val<l) ())=(l:K):=by
 induction B with
 |zero=>
   have h:l=0:=by omega
   subst l;unfold sumV;grind
 |succ B ih=>
   simp only[sumV]
   by_cases h:l≤B
   · have hPrev:=ih h
     have he:(fun i:Fin B=>indicator (K:=K) (fun _:Unit=>i.castSucc.val<l) ())=
       (fun i:Fin B=>indicator (K:=K) (fun _:Unit=>i.val<l) ()):=rfl
     rw[he,hPrev,ind_eq_zero _ _ (by change ¬B<l;omega)];grind
   · have hEq:l=B+1:=by omega
     have hPrev:(fun i:Fin B=>indicator (K:=K) (fun _:Unit=>i.castSucc.val<l) ())=(fun _=>1):=by
       funext i;apply ind_eq_one;change i.val<l;omega
     rw[hPrev,sum_const,ind_eq_one _ _ (by change B<l;omega),hEq]
     grind
noncomputable def layer {Ω:Type}{m:Nat}(D:Fin m→Ω→Prop)(load:Fin m→Nat)(k:Nat)(x:Ω):K:=
 countSet (fun i y=>k<load i∧D i y) x
noncomputable def layerMass {m:Nat}(load:Fin m→Nat)(k:Nat):K:=countSet (fun i (_:Unit)=>k<load i) ()
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem layer_sum {Ω:Type}{m B:Nat}(D:Fin m→Ω→Prop)(load:Fin m→Nat)(hl:∀i,load i≤B)(x:Ω):
 sumV (fun k:Fin B=>layer (K:=K) D load k.val x)=sumV (fun i=>(load i:K)*indicator (D i) x):=by
 unfold layer countSet
 rw[sumV_swap]
 congr 1;funext i
 classical
 by_cases h:D i x
 · have he:(fun k:Fin B=>indicator (K:=K) (fun y=>k.val<load i∧D i y) x)=
     (fun k:Fin B=>indicator (K:=K) (fun _:Unit=>k.val<load i) ()):=by
       funext k
       by_cases hk:k.val<load i
       · rw[ind_eq_one _ _ ⟨hk,h⟩,ind_eq_one (fun _:Unit=>k.val<load i) () hk]
       · rw[ind_eq_zero _ _ (fun h=>hk h.1),ind_eq_zero (fun _:Unit=>k.val<load i) () hk]
   rw[he,threshold_sum B (load i) (hl i),ind_eq_one _ _ h];grind
 · have he:(fun k:Fin B=>indicator (K:=K) (fun y=>k.val<load i∧D i y) x)=(fun _=>0):=by
       funext j;exact ind_eq_zero _ _ (fun hx=>h hx.2)
   rw[he,sum_zero,ind_eq_zero _ _ h];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem layer_mass_sum {m B:Nat}(load:Fin m→Nat)(hl:∀i,load i≤B):
 sumV (fun k:Fin B=>layerMass (K:=K) load k.val)=sumV (fun i=>(load i:K)):=by
 have h:=layer_sum (K:=K) (B:=B) (fun _:Fin m=>fun (_:Unit)=>True) load hl ()
 have he:∀k,layer (K:=K) (fun _:Fin m=>fun _:Unit=>True) load k ()=layerMass load k:=by
   intro k;unfold layer layerMass countSet
   congr 1;funext j
   have h:(fun _:Unit=>k<load j∧True)=(fun _=>k<load j):=by funext x;apply propext;grind
   change indicator (K:=K) (fun _:Unit=>k<load j∧True) ()=indicator (fun _:Unit=>k<load j) ()
   rw[h]
 have e1:(fun k:Fin B=>layer (K:=K) (fun _:Fin m=>fun _:Unit=>True) load k.val ())=
   (fun k:Fin B=>layerMass (K:=K) load k.val):=funext (fun k=>he k.val)
 have e2:(fun i:Fin m=>(load i:K)*indicator (fun _:Unit=>True) ())=(fun i=>(load i:K)):=by
   funext i;rw[ind_eq_one _ _ True.intro];grind
 rwa[e1,e2] at h
theorem layer_nonnegative {Ω:Type}{m:Nat}(D:Fin m→Ω→Prop)(load:Fin m→Nat)(k:Nat)(x:Ω):
 0≤layer (K:=K) D load k x:=by
 unfold layer countSet
 have h:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun i=>indicator (fun y=>k<load i∧D i y) x) (fun i=>ind_pos _ x)
 rwa[sum_zero] at h
theorem weighted_layers_from_loads {Ω:Type}{m B:Nat}(P:Volume Ω K)(w v N:Ω→K)
 (hw:P.valid w)(hv:P.valid v)(hN:P.valid N)(hw0:∀x,0≤w x)(hv0:∀x,0≤v x)(hN0:∀x,0≤N x)
 (D:Fin m→Ω→Prop)(load:Fin m→Nat)(hl:∀i,load i≤B)
 (hF:∀k:Fin B,P.valid (layer (K:=K) D load k.val))
 (hCover:∀x,N x≤sumV (fun i=>(load i:K)*indicator (D i) x))
 (C A:K)(hC:0≤C)(hA:0≤A)(hWeight:∀x,0<N x→w x≤C*v x)
 (hSub:∀k:Fin B,energy P v (layer D load k.val)≤A*layerMass load k.val):
 energy P w N≤C*(B:K)*A*sumV (fun i=>(load i:K)):=by
 apply finite_layer_energy P w v N hw hv hN hw0 hv0 hN0 (fun k:Fin B=>layer D load k.val) hF
   (fun k x=>layer_nonnegative D load k.val x)
   (fun x=>by rw[layer_sum D load hl];exact hCover x) C A hC hA hWeight
   (fun k=>layerMass load k.val) _ (layer_mass_sum load hl) hSub
end R141WeightedDyadic
#print axioms R141WeightedDyadic.layer_sum
#print axioms R141WeightedDyadic.weighted_layers_from_loads

namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unit_vector_sum {n:Nat}(j:Fin n):sumV (unitV (K:=K) j)=1:=by
 have h:=unit_sum (K:=K) j (fun _=>1)
 have e:(fun i=>unitV (K:=K) j i*1)=unitV j:=by funext i;grind
 rwa[e] at h
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tag_indicator_rect (n a b:Nat)(p:Prop):
 sumV (fun i:Fin n=>sumV (fun j:Fin n=>indicator (K:=K) (fun _:Unit=>p∧i.val=a∧j.val=b) ()))=
 indicator (fun _:Unit=>p∧a<n∧b<n) ():=by
 classical
 by_cases h:p∧a<n∧b<n
 · let i0:Fin n:=⟨a,h.2.1⟩
   let j0:Fin n:=⟨b,h.2.2⟩
   have hr:∀i:Fin n,sumV (fun j:Fin n=>indicator (K:=K) (fun _:Unit=>p∧i.val=a∧j.val=b) ())=unitV i0 i:=by
     intro i
     by_cases hi:i=i0
     · subst i
       have e:(fun j:Fin n=>indicator (K:=K) (fun _:Unit=>p∧i0.val=a∧j.val=b) ())=unitV j0:=by
         funext j;unfold unitV
         by_cases hj:j=j0
         · rw[if_pos hj]
           exact ind_eq_one _ _ ⟨h.1,rfl,by rw[hj]⟩
         · rw[if_neg hj]
           exact ind_eq_zero _ _ (fun hx=>hj (Fin.ext hx.2.2))
       rw[e,unit_vector_sum]
       unfold unitV;rw[if_pos rfl]
     · have e:(fun j:Fin n=>indicator (K:=K) (fun _:Unit=>p∧i.val=a∧j.val=b) ())=(fun _=>0):=by
         funext j;exact ind_eq_zero _ _ (fun hx=>hi (Fin.ext hx.2.1))
       rw[e,sum_zero]
       unfold unitV;rw[if_neg hi]
   have e:(fun i:Fin n=>sumV (fun j:Fin n=>indicator (K:=K) (fun _:Unit=>p∧i.val=a∧j.val=b) ()))=unitV i0:=funext hr
   rw[e,unit_vector_sum,ind_eq_one (fun _:Unit=>p∧a<n∧b<n) () h]
 · have e:(fun i:Fin n=>sumV (fun j:Fin n=>indicator (K:=K) (fun _:Unit=>p∧i.val=a∧j.val=b) ()))=(fun _=>0):=by
     funext i
     have ee:(fun j:Fin n=>indicator (K:=K) (fun _:Unit=>p∧i.val=a∧j.val=b) ())=(fun _=>0):=by
       funext j
       apply ind_eq_zero
       intro hx
       apply h
       exact ⟨hx.1,by rw[←hx.2.1];exact i.isLt,by rw[←hx.2.2];exact j.isLt⟩
     rw[ee,sum_zero]
   rw[e,sum_zero,ind_eq_zero (fun _:Unit=>p∧a<n∧b<n) () h]
noncomputable def tagClass {Ω:Type}{m:Nat}(active:Ω→Fin m→Prop)(first second:Ω→Fin m→Nat)(i j:Nat)(x:Ω):K:=
 sumV (fun l=>indicator (fun _:Unit=>active x l∧first x l=i∧second x l=j) ())
noncomputable def tagTotal {Ω:Type}{m:Nat}(active:Ω→Fin m→Prop)(x:Ω):K:=
 sumV (fun l=>indicator (fun _:Unit=>active x l) ())
noncomputable def tagRect {Ω:Type}{m:Nat}(active:Ω→Fin m→Prop)(first second:Ω→Fin m→Nat)(n:Nat)(x:Ω):K:=
 sumV (fun i:Fin n=>sumV (fun j:Fin n=>tagClass active first second i.val j.val x))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tag_rect_identity {Ω:Type}{m:Nat}(active:Ω→Fin m→Prop)(first second:Ω→Fin m→Nat)(n:Nat)(x:Ω):
 tagRect (K:=K) active first second n x=
 sumV (fun l=>indicator (fun _:Unit=>active x l∧first x l<n∧second x l<n) ()):=by
 unfold tagRect tagClass
 let f:=fun (i j:Fin n)(l:Fin m)=>indicator (K:=K) (fun _:Unit=>active x l∧first x l=i.val∧second x l=j.val) ()
 change sumV (fun i=>sumV (fun j=>sumV (fun l=>f i j l)))=_
 have e:(fun i:Fin n=>sumV (fun j:Fin n=>sumV (fun l:Fin m=>f i j l)))=
   (fun i:Fin n=>sumV (fun l:Fin m=>sumV (fun j:Fin n=>f i j l))):=by funext i;exact sumV_swap (f i)
 rw[e,sumV_swap]
 congr 1;funext l
 have he:(fun i:Fin n=>sumV (fun j:Fin n=>f i j l))=
   (fun i:Fin n=>sumV (fun j:Fin n=>indicator (K:=K) (fun _:Unit=>active x l∧i.val=first x l∧j.val=second x l) ())):=by
     funext i;congr 1;funext j
     have h:(fun _:Unit=>active x l∧first x l=i.val∧second x l=j.val)=
       (fun _:Unit=>active x l∧i.val=first x l∧j.val=second x l):=by funext z;apply propext;grind
     unfold f;rw[h]
 rw[he,tag_indicator_rect]
theorem tags_bounded {m:Nat}(a b:Fin m→Nat):∃n:Nat,∀l,a l<n∧b l<n:=by
 induction m with
 |zero=>exact ⟨0,fun l=>Fin.elim0 l⟩
 |succ m ih=>
   obtain ⟨n,h⟩:=ih (fun l=>a l.castSucc) (fun l=>b l.castSucc)
   let M:=max n (max (a (Fin.last m)+1) (b (Fin.last m)+1))
   refine ⟨M,?_⟩
   intro l
   refine Fin.lastCases ?_ (fun i=>?_) l
   · unfold M;omega
   · have hh:=h i;unfold M;omega
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tag_rect_eventual {Ω:Type}{m:Nat}(active:Ω→Fin m→Prop)(a b:Ω→Fin m→Nat)(x:Ω):
 ∃N:Nat,∀n,N≤n→tagRect (K:=K) active a b n x=tagTotal active x:=by
 obtain ⟨N,hN⟩:=tags_bounded (a x) (b x)
 refine ⟨N,?_⟩
 intro n hn
 rw[tag_rect_identity]
 unfold tagTotal
 congr 1;funext l
 have e:(fun _:Unit=>active x l∧a x l<n∧b x l<n)=(fun _:Unit=>active x l):=by
   funext z;apply propext
   have hh:=hN l
   grind
 rw[e]
theorem tag_rect_nonnegative {Ω:Type}{m:Nat}(active:Ω→Fin m→Prop)(a b:Ω→Fin m→Nat)(n:Nat)(x:Ω):
 0≤tagRect (K:=K) active a b n x:=by
 rw[tag_rect_identity]
 have h:=R141Packing.sum_le (fun _:Fin m=>(0:K)) (fun l=>indicator (fun _:Unit=>active x l∧a x l<n∧b x l<n) ()) (fun l=>ind_pos _ ())
 rwa[sum_zero] at h
theorem tag_rect_mono {Ω:Type}{m:Nat}(active:Ω→Fin m→Prop)(a b:Ω→Fin m→Nat)(n N:Nat)(hn:n≤N)(x:Ω):
 tagRect (K:=K) active a b n x≤tagRect active a b N x:=by
 rw[tag_rect_identity,tag_rect_identity]
 apply R141Packing.sum_le
 intro l
 classical
 by_cases h:active x l∧a x l<n∧b x l<n
 · have h' :active x l∧a x l<N∧b x l<N:=⟨h.1,by omega,by omega⟩
   rw[ind_eq_one (fun _:Unit=>active x l∧a x l<n∧b x l<n) () h,ind_eq_one (fun _:Unit=>active x l∧a x l<N∧b x l<N) () h'];grind
 · rw[ind_eq_zero (fun _:Unit=>active x l∧a x l<n∧b x l<n) () h];exact ind_pos _ ()
end R141WeightedDyadic
#print axioms R141WeightedDyadic.tag_rect_identity
#print axioms R141WeightedDyadic.tag_rect_eventual

namespace R141WeightedDyadic
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141PositiveRoots R141AffineFrame R141WeightedNorm R141Dyadic R141SliceMain R141Polar R141Packing SmartRealCompactness SmartSupConvolution R141Admissible
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
-- Ordinary monotone convergence for nonnegative integrable functions. Its
-- only use below is pointwise eventually constant truncations of finite labels.
structure MonotoneVolume {Ω:Type}(P:Volume Ω K) where
 upper:∀f:Nat→Ω→K,∀g:Ω→K,
   (∀n,P.valid (f n))→P.valid g→(∀n x,0≤f n x)→
   (∀n N,n≤N→∀x,f n x≤f N x)→(∀x,∃N:Nat,∀n,N≤n→f n x=g x)→
   ∀B:K,(∀n,P.I (f n)≤B)→P.I g≤B
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dyadic_pow_same (r:K)(n:Nat):powN r n=power r n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only[powN,power,ih];grind
noncomputable def classFactor (sup:SupExists (K:=K))(d i j:Nat):K:=
 let x:=coarseScale (K:=K) d i*coarseScale d j
 x*(power (posRoot sup d x) (d-1))⁻¹*(power (posRoot sup (denom d) x) 2)⁻¹
theorem countable_dyadic_energy (sup:SupExists (K:=K)){Ω:Type}{m:Nat}(P:Volume Ω K)(MC:MonotoneVolume P)
 (w:Ω→K)(hw:P.valid w)(hw0:∀x,0≤w x)(active:Ω→Fin m→Prop)(a b:Ω→Fin m→Nat)
 (hFull:P.valid (tagTotal (K:=K) active))(hClass:∀i j,P.valid (tagClass (K:=K) active a b i j))
 (d:Nat)(hd:0<d)(B:K)(hB:0≤B)
 (hBounds:∀i j,energy P w (tagClass active a b i j)≤B*classFactor sup d i j):
 energy P w (tagTotal active)≤16*B:=by
 obtain ⟨A,hA,hAB⟩:∃A:K,0≤A∧A*A=B:=by
   by_cases h:B=0
   · exact ⟨0,by grind,by grind⟩
   · let A:=posRoot sup 2 B
     have h:=root_spec sup 2 (by omega) B (by grind)
     have hh:power A 2=B:=h.2
     simp only[power] at hh
     exact ⟨A,by unfold A;have h':=h.1;grind,by grind⟩
 let r:K:=(2:K)⁻¹
 have hr:0<r:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have hr1:r<1:=by unfold r;grind
 have hClass':∀i j,energy P w (tagClass active a b i j)≤(A*powN r i*powN r j)*(A*powN r i*powN r j):=by
   intro i j
   have h:=coarse_decay_factor sup d i j hd
   change classFactor sup d i j≤(power r i*power r j)*(power r i*power r j) at h
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left h hB
   have hh:=Std.le_trans (hBounds i j) hm
   rw[dyadic_pow_same,dyadic_pow_same]
   rw[←hAB] at hh
   have he:(A*A)*((power r i*power r j)*(power r i*power r j))=(A*power r i*power r j)*(A*power r i*power r j):=by grind
   rwa[he] at hh
 have hPartialValid:∀n,P.valid (tagRect (K:=K) active a b n):=by
   intro n
   exact finite_sum_valid P.toDomain _ (fun i:Fin n=>finite_sum_valid P.toDomain _ (fun j:Fin n=>hClass i.val j.val))
 have hPartial:∀n,energy P w (tagRect active a b n)≤16*B:=by
   intro n
   have h:=two_dyadic_energy P w hw hw0 (fun (i j:Fin n)=>tagClass active a b i.val j.val)
       (fun i j=>hClass i.val j.val) A r hA (by grind) hr1 (fun i j=>hClass' i.val j.val)
   have e:(A*(1-r)⁻¹*(1-r)⁻¹)*(A*(1-r)⁻¹*(1-r)⁻¹)=16*B:=by
     unfold r
     have ee:(1-(2:K)⁻¹)⁻¹=2:=by grind
     rw[ee]
     grind
   rw[e] at h
   exact h
 let f:=fun n x=>w x*(tagRect active a b n x*tagRect active a b n x)
 let g:=fun x=>w x*(tagTotal active x*tagTotal active x)
 have hFv:∀n,P.valid (f n):=fun n=>P.mul _ _ hw (P.mul _ _ (hPartialValid n) (hPartialValid n))
 have hGv:P.valid g:=P.mul _ _ hw (P.mul _ _ hFull hFull)
 have hF0:∀n x,0≤f n x:=by
   intro n x
   have h:=tag_rect_nonnegative (K:=K) active a b n x
   exact OrderedRing.mul_nonneg (hw0 x) (OrderedRing.mul_nonneg h h)
 have hFm:∀n N,n≤N→∀x,f n x≤f N x:=by
   intro n N hn x
   have h:=tag_rect_mono (K:=K) active a b n N hn x
   have h0:=tag_rect_nonnegative (K:=K) active a b n x
   have hN:=tag_rect_nonnegative (K:=K) active a b N x
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right h h0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h hN
   have h3:tagRect (K:=K) active a b n x*tagRect active a b n x≤
      tagRect active a b N x*tagRect active a b N x:=by grind
   exact OrderedRing.mul_le_mul_of_nonneg_left h3 (hw0 x)
 have hEv:∀x,∃N:Nat,∀n,N≤n→f n x=g x:=by
   intro x
   obtain ⟨N,hN⟩:=tag_rect_eventual (K:=K) active a b x
   refine ⟨N,?_⟩
   intro n hn
   unfold f g;rw[hN n hn]
 exact MC.upper f g hFv hGv hF0 hFm hEv (16*B) hPartial
end R141WeightedDyadic
#print axioms R141WeightedDyadic.countable_dyadic_energy

