import SmartNetworkCompact
namespace SmartNetworkFeasible
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkMinimax SmartNetworkCompact
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
inductive Coordinate (n:Nat) where
 | fixed (a:K)
 | free (i:Fin n)
def eval {n:Nat}(x:Vec (K:=K) n):Coordinate (K:=K) n→K
 | .fixed a=>a
 | .free i=>x i
def variation {n:Nat}(e:Vec (K:=K) n):Coordinate (K:=K) n→K
 | .fixed _=>0
 | .free i=>e i
def unitCoeff {n:Nat}(p:Coordinate (K:=K) n)(k:Fin n):K:=
 match p with
 | .fixed _=>0
 | .free i=>if k=i then 1 else 0
def plusStep {n:Nat}(x e:Vec (K:=K) n)(t:K):Vec (K:=K) n:=fun k=>x k+t*e k
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem eval_step {n:Nat}(x e:Vec (K:=K) n)(t:K)(p:Coordinate (K:=K) n):
 eval (plusStep x e t) p=eval x p+t*variation e p:=by
 cases p <;> simp[eval,variation,plusStep] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem variation_dot {n:Nat}(e:Vec (K:=K) n)(p:Coordinate (K:=K) n):
 variation e p=dot (unitCoeff p) e:=by
 cases p with
 | fixed a=>
   unfold variation dot unitCoeff
   have he:(fun i:Fin n=>(0:K)*e i)=(fun _=>0):=by funext i;grind
   rw[he,sumV_zero]
 | free i=>
   unfold variation dot unitCoeff
   have he:(fun k=>(if k=i then (1:K) else 0)*e k)=(fun k=>if k=i then e i else 0):=by
     funext k
     by_cases h:k=i
     · subst k;simp;grind
     · simp[h];grind
   rw[he,sum_single]
def dval {n d:Nat}(x:Vec (K:=K) n)(p q:Fin d→Coordinate (K:=K) n):Vec (K:=K) d:=
 fun l=>eval x (p l)-eval x (q l)
def dvar {n d:Nat}(e:Vec (K:=K) n)(p q:Fin d→Coordinate (K:=K) n):Vec (K:=K) d:=
 fun l=>variation e (p l)-variation e (q l)
def gradient {n d:Nat}(x:Vec (K:=K) n)(p q:Fin d→Coordinate (K:=K) n):Vec (K:=K) n:=
 fun k=>sumV (fun l=>dval x p q l*(unitCoeff (p l) k-unitCoeff (q l) k))
def objective {n d:Nat}(x:Vec (K:=K) n)(p q:Fin d→Coordinate (K:=K) n)(b:K):K:=
 dot (dval x p q) (dval x p q)-b
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gradient_dot {n d:Nat}(x e:Vec (K:=K) n)(p q:Fin d→Coordinate (K:=K) n):
 dot (gradient x p q) e=dot (dval x p q) (dvar e p q):=by
 unfold dot gradient
 have he:(fun k=>sumV (fun l=>dval x p q l*(unitCoeff (p l) k-unitCoeff (q l) k))*e k)=
   (fun k=>sumV (fun l=>dval x p q l*((unitCoeff (p l) k-unitCoeff (q l) k)*e k))):=by
   funext k
   have he':(fun l=>dval x p q l*((unitCoeff (p l) k-unitCoeff (q l) k)*e k))=
     (fun l=>e k*(dval x p q l*(unitCoeff (p l) k-unitCoeff (q l) k))):=by funext l;grind
   rw[he',sumV_mul_left];grind
 rw[he,sum_comm];congr 1;funext l
 rw[sumV_mul_left]
 congr 1
 unfold dvar
 rw[variation_dot,variation_dot]
 unfold dot
 rw[←sum_sub];congr 1;funext k;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem objective_step {n d:Nat}(x e:Vec (K:=K) n)(p q:Fin d→Coordinate (K:=K) n)(b t:K):
 objective (plusStep x e t) p q b=objective x p q b+2*t*dot (gradient x p q) e+t*t*dot (dvar e p q) (dvar e p q):=by
 rw[gradient_dot]
 unfold objective dot
 have he:(fun k=>dval (plusStep x e t) p q k*dval (plusStep x e t) p q k)=
   (fun k=>dval x p q k*dval x p q k+2*t*(dval x p q k*dvar e p q k)+t*t*(dvar e p q k*dvar e p q k)):=by
   funext k;unfold dval dvar;rw[eval_step,eval_step];grind
 rw[he,sum_add,sum_add,sumV_mul_left,sumV_mul_left];grind
theorem eval_cont {n:Nat}(p:Coordinate (K:=K) n):Cont (fun x=>eval x p):=by
 cases p with
 | fixed a=>exact cont_const a
 | free i=>exact cont_coord i
theorem objective_cont {n d:Nat}(p q:Fin d→Coordinate (K:=K) n)(b:K):Cont (fun x=>objective x p q b):=by
 have hdc:∀k,Cont (fun x=>dval x p q k):=fun k=>cont_sub _ _ (eval_cont (p k)) (eval_cont (q k))
 have hnorm:Cont (fun x:Vec (K:=K) n=>distSq (dval x p q) (fun _=>0)):=cont_composition (fun x=>dval x p q) hdc _ (cont_dist (fun _=>0))
 have he: (fun x:Vec (K:=K) n=>objective x p q b)=(fun x=>distSq (dval x p q) (fun _=>0)-b):=by
   funext x;unfold objective distSq dot
   congr 1;congr 1;funext k;grind
 rw[he]
 exact cont_sub _ _ hnorm (cont_const b)
noncomputable def clip (a b x:K):K:=by
 classical
 exact if x<a then a else if b<x then b else x
theorem clip_bound (a b x:K)(hab:a≤b):a≤clip a b x∧clip a b x≤b:=by
 classical
 unfold clip
 split <;> try split
 all_goals grind
theorem clip_fixed (a b x:K)(h1:a≤x)(h2:x≤b):clip a b x=x:=by
 classical
 have hn:¬x<a:=by grind
 have hn2:¬b<x:=by grind
 rw[clip,if_neg hn,if_neg hn2]
theorem clip_nonexpansive (a b x y:K)(hab:a≤b):(clip a b x-clip a b y)*(clip a b x-clip a b y)≤(x-y)*(x-y):=by
 classical
 have hlin:∀u v:K,u≤v→0≤clip a b v-clip a b u∧clip a b v-clip a b u≤v-u:=by
   intro u v huv
   unfold clip
   split <;> try split <;> try split <;> try split
   all_goals grind
 have hsq:∀s t:K,0≤s→s≤t→s*s≤t*t:=by
   intro s t hs hst
   have h1:=OrderedRing.mul_nonneg (by grind:0≤t-s) (by grind:0≤t+s)
   grind
 by_cases h:x≤y
 · have hh:=hlin x y h
   have h':=hsq _ _ hh.1 hh.2
   grind
 · have hh:=hlin y x (by grind)
   exact hsq _ _ hh.1 hh.2
noncomputable def clipVec {n:Nat}(a b:K)(x:Vec (K:=K) n):Vec (K:=K) n:=fun k=>clip a b (x k)
def fixedBound {n:Nat}(a b:K):Coordinate (K:=K) n→Prop
 | .fixed x=>a≤x∧x≤b
 | .free _=>True
theorem eval_clip {n:Nat}(a b:K)(x:Vec (K:=K) n)(p:Coordinate (K:=K) n)(h:fixedBound a b p):
 eval (clipVec a b x) p=clip a b (eval x p):=by
 cases p with
 | fixed v=>exact (clip_fixed a b v h.1 h.2).symm
 | free i=>rfl
theorem objective_clip {n d:Nat}(p q:Fin d→Coordinate (K:=K) n)(f:K)
 (a b:K)(hab:a≤b)(hp:∀i,fixedBound a b (p i))(hq:∀i,fixedBound a b (q i))(x:Vec (K:=K) n):
 objective (clipVec a b x) p q f≤objective x p q f:=by
 unfold objective dot
 have hh:∀i,dval (clipVec a b x) p q i*dval (clipVec a b x) p q i≤dval x p q i*dval x p q i:=by
   intro i;unfold dval
   rw[eval_clip a b x (p i) (hp i),eval_clip a b x (q i) (hq i)]
   exact clip_nonexpansive a b _ _ hab
 have h:=sumV_mono _ _ hh
 grind
theorem cube_closed {n:Nat}(a b:K):VecOpen (fun x:Vec (K:=K) n=>¬Cube a b x):=by
 classical
 intro x hx
 have he:∃i,x i<a∨b<x i:=by
   by_cases h:∃i,x i<a∨b<x i
   · exact h
   · exfalso;apply hx;intro i
     by_cases h1:a≤x i
     · by_cases h2:x i≤b
       · exact ⟨h1,h2⟩
       · exact False.elim (h ⟨i,Or.inr (by grind)⟩)
     · exact False.elim (h ⟨i,Or.inl (by grind)⟩)
 obtain ⟨i,h1|h2⟩:=he
 · obtain ⟨r,hr,hh⟩:=cont_lt_open _ (cont_coord i) a x h1
   exact ⟨r,hr,fun y hy hc=>by have:=hh y hy;have:=(hc i).1;grind⟩
 · obtain ⟨r,hr,hh⟩:=cont_gt_open _ (cont_coord i) b x h2
   exact ⟨r,hr,fun y hy hc=>by have:=hh y hy;have:=(hc i).2;grind⟩
#print axioms SmartNetworkFeasible.objective_step
#print axioms SmartNetworkFeasible.objective_clip
theorem global_minimax [CompleteOrder K] {n d m:Nat}(p q:Fin (m+1)→Fin d→Coordinate (K:=K) n)
 (b:Fin (m+1)→K)(A B:K)(hAB:A≤B)
 (hp:∀j i,fixedBound A B (p j i))(hq:∀j i,fixedBound A B (q j i)):
 ∃x r,(∀i,objective x (p i) (q i) (b i)≤r)∧∀y,∃i,r≤objective y (p i) (q i) (b i):=by
 let f:=fun x=>maxVal (fun i=>objective x (p i) (q i) (b i))
 have hf:Cont f:=cont_max _ (fun i=>objective_cont _ _ _)
 let x0:Vec (K:=K) n:=fun _=>A
 have hx0:Cube A B x0:=fun i=>⟨by grind,hAB⟩
 have hl:∀x,Cube A B x→ -b 0≤f x:=by
   intro x _
   have h:=maxVal_ge (fun i=>objective x (p i) (q i) (b i)) 0
   change objective x (p 0) (q 0) (b 0)≤f x at h
   unfold objective at h
   have hn:=dot_nonneg (dval x (p 0) (q 0))
   grind
 obtain ⟨x,hx,hmin⟩:=compact_minimum (Cube A B) (cube_closed A B) A B hAB (fun y hy=>hy) ⟨x0,hx0⟩ f hf ⟨-b 0,hl⟩
 refine ⟨x,f x,fun i=>maxVal_ge (fun j=>objective x (p j) (q j) (b j)) i,?_⟩
 intro y
 let y':=clipVec A B y
 have hy':Cube A B y':=fun i=>clip_bound A B (y i) hAB
 have hmin':=hmin y' hy'
 obtain ⟨i,hi⟩:=maxVal_attain (fun j=>objective y' (p j) (q j) (b j))
 change objective y' (p i) (q i) (b i)=f y' at hi
 have hc:=objective_clip (p i) (q i) (b i) A B hAB (hp i) (hq i) y
 change objective y' (p i) (q i) (b i)≤objective y (p i) (q i) (b i) at hc
 exact ⟨i,by grind⟩
theorem no_active_gradient_separation {n d m:Nat}(p q:Fin (m+1)→Fin d→Coordinate (K:=K) n)
 (b:Fin (m+1)→K)(x:Vec (K:=K) n)(r:K)
 (hx:∀i,objective x (p i) (q i) (b i)≤r)
 (hm:∀y,∃i,r≤objective y (p i) (q i) (b i)):
 ¬∃e:Vec (K:=K) n,∀i,objective x (p i) (q i) (b i)=r→dot (gradient x (p i) (q i)) e<0:=by
 rintro ⟨e,he⟩
 have hloc:∀i,∃s:K,0<s∧∀t:K,0<t→t<s→objective (plusStep x e t) (p i) (q i) (b i)<r:=by
   intro i
   obtain ⟨s,hs,h⟩:=active_descent (objective x (p i) (q i) (b i)) r (-dot (gradient x (p i) (q i)) e)
     (dot (dvar e (p i) (q i)) (dvar e (p i) (q i))) (hx i) (dot_nonneg _) (fun hi=>by have:=he i hi;grind)
   refine ⟨s,hs,?_⟩
   intro t ht hts
   have hh:=h t ht hts
   rw[objective_step]
   grind
 obtain ⟨s,hs,h⟩:=finite_common_positive _ hloc
 let t:=s/2
 have ht:0<t:=positive_div _ _ hs (by grind)
 have hts:t<s:=by unfold t;grind
 obtain ⟨i,hi⟩:=hm (plusStep x e t)
 have hh:=h t ht hts i
 grind
theorem active_gradient_weights [CompleteOrder K] {n d m:Nat}(p q:Fin (m+1)→Fin d→Coordinate (K:=K) n)
 (b:Fin (m+1)→K)(x:Vec (K:=K) n)(r:K)
 (hx:∀i,objective x (p i) (q i) (b i)≤r)
 (hm:∀y,∃i,r≤objective y (p i) (q i) (b i)):
 ∃a:Fin (m+1)→K,(∀i,0≤a i)∧sumV a=1∧
 (∀k,sumV (fun i=>a i*gradient x (p i) (q i) k)=0)∧
 (∀i,a i≠0→objective x (p i) (q i) (b i)=r):=by
 let z:Vec (K:=K) n:=fun _=>0
 let c:=fun i=>gradient x (p i) (q i)
 let r2:=fun i=>distSq z (c i)-objective x (p i) (q i) (b i)
 have hF:∀i,fball (c i) (r2 i) z=objective x (p i) (q i) (b i):=by intro i;unfold fball r2;grind
 obtain ⟨j,hj⟩:=hm x
 have hact:fball (c j) (r2 j) z=r:=by rw[hF];have:=hx j;grind
 have hne:=single_active_weight c r2 z r j hact
 have hproj:=active_projection_exists c r2 z r hne
 obtain ⟨a,ha,hs,hcenter,hactive⟩|hsep:=active_separation_or_center c r2 z r hproj
 · refine ⟨a,ha,hs,hcenter,?_⟩
   intro i hi
   have h:=hactive i hi
   rw[hF] at h
   exact h
 · exfalso
   apply no_active_gradient_separation p q b x r hx hm
   obtain ⟨e,he⟩:=hsep
   refine ⟨e,?_⟩
   intro i hi
   have hi':fball (c i) (r2 i) z=r:=by rw[hF,hi]
   have h:=he i hi'
   have heq:dot (fun k=>z k-c i k) e= -dot (gradient x (p i) (q i)) e:=by
     unfold dot z c
     have hh:(fun k=>((0:K)-gradient x (p i) (q i) k)*e k)=(fun k=>-(1:K)*(gradient x (p i) (q i) k*e k)):=by funext k;grind
     rw[hh,sumV_mul_left];grind
   rw[heq] at h
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem weighted_gradient_zero {n d m:Nat}(p q:Fin (m+1)→Fin d→Coordinate (K:=K) n)
 (a:Fin (m+1)→K)(x e:Vec (K:=K) n)
 (ha:∀k,sumV (fun i=>a i*gradient x (p i) (q i) k)=0):
 sumV (fun i=>a i*dot (gradient x (p i) (q i)) e)=0:=by
 unfold dot
 have he:(fun i=>a i*sumV (fun k=>gradient x (p i) (q i) k*e k))=
   (fun i=>sumV (fun k=>a i*(gradient x (p i) (q i) k*e k))):=by funext i;rw[sumV_mul_left]
 rw[he,sum_comm]
 have hh:(fun k=>sumV (fun i=>a i*(gradient x (p i) (q i) k*e k)))=(fun _=>0):=by
   funext k
   have he':(fun i=>a i*(gradient x (p i) (q i) k*e k))=(fun i=>e k*(a i*gradient x (p i) (q i) k)):=by funext i;grind
   rw[he',sumV_mul_left,ha];grind
 rw[hh,sumV_zero]
theorem weighted_minimum_at_stationary {n d m:Nat}(p q:Fin (m+1)→Fin d→Coordinate (K:=K) n)
 (b:Fin (m+1)→K)(a:Fin (m+1)→K)(x y:Vec (K:=K) n)
 (ha:∀i,0≤a i)(hz:∀k,sumV (fun i=>a i*gradient x (p i) (q i) k)=0):
 sumV (fun i=>a i*objective x (p i) (q i) (b i))≤sumV (fun i=>a i*objective y (p i) (q i) (b i)):=by
 let e:=fun k=>y k-x k
 have he:plusStep x e 1=y:=by funext k;unfold plusStep e;grind
 have hh:∀i,objective y (p i) (q i) (b i)=objective x (p i) (q i) (b i)+2*dot (gradient x (p i) (q i)) e+
   dot (dvar e (p i) (q i)) (dvar e (p i) (q i)):=by
   intro i;have h:=objective_step x e (p i) (q i) (b i) 1
   rw[he] at h;grind
 have hs:(fun i=>a i*objective y (p i) (q i) (b i))=
  (fun i=>a i*objective x (p i) (q i) (b i)+2*(a i*dot (gradient x (p i) (q i)) e)+
   a i*dot (dvar e (p i) (q i)) (dvar e (p i) (q i))):=by
   funext i;rw[hh];grind
 rw[hs,sum_add,sum_add,sumV_mul_left,weighted_gradient_zero p q a x e hz]
 have hn:=sumV_nonneg (fun i=>a i*dot (dvar e (p i) (q i)) (dvar e (p i) (q i)))
   (fun i=>OrderedRing.mul_nonneg (ha i) (dot_nonneg _))
 grind
theorem exact_finite_weighted_feasibility [CompleteOrder K] {n d m:Nat}
 (p q:Fin (m+1)→Fin d→Coordinate (K:=K) n)(b:Fin (m+1)→K)(hb:∀i,0≤b i)
 (A B:K)(hAB:A≤B)(hp:∀j i,fixedBound A B (p j i))(hq:∀j i,fixedBound A B (q j i)):
 (∃x,∀i,objective x (p i) (q i) (b i)≤0)↔
 (∀w:Fin (m+1)→K,(∀i,0<w i)→∃x,sumV (fun i=>w i*objective x (p i) (q i) (b i))≤0):=by
 constructor
 · rintro ⟨x,hx⟩ w hw
   refine ⟨x,?_⟩
   have hn:=sumV_mono (fun i=>w i*objective x (p i) (q i) (b i)) (fun _=>0) (fun i=>by
     have h:=OrderedRing.mul_le_mul_of_nonneg_left (hx i) (by have:=hw i;grind:0≤w i)
     grind)
   rw[sumV_zero] at hn
   exact hn
 · intro hW
   obtain ⟨x,r,hx,hmin⟩:=global_minimax p q b A B hAB hp hq
   by_cases hr:r≤0
   · exact ⟨x,fun i=>by have:=hx i;grind⟩
   · obtain ⟨a,ha,has,hz,hact⟩:=active_gradient_weights p q b x r hx hmin
     have hwx:sumV (fun i=>a i*objective x (p i) (q i) (b i))=r:=by
       have he:(fun i=>a i*objective x (p i) (q i) (b i))=(fun i=>r*a i):=by
         funext i
         by_cases h:a i=0
         · rw[h];grind
         · rw[hact i h];grind
       rw[he,sumV_mul_left,has];grind
     let S:=sumV b
     have hS:0≤S:=sumV_nonneg b hb
     let eps:=r/(2*(S+1))
     have heps:0<eps:=positive_div _ _ (by grind) (by grind)
     let w:=fun i=>a i+eps
     obtain ⟨y,hy⟩:=hW w (fun i=>by unfold w;have:=ha i;grind)
     have hwmin:=weighted_minimum_at_stationary p q b a x y ha hz
     rw[hwx] at hwmin
     have hn:∀i,-b i≤objective y (p i) (q i) (b i):=by
       intro i;unfold objective;have:=dot_nonneg (dval y (p i) (q i));grind
     have hsum:=sumV_mono (fun i=> -(b i)) (fun i=>objective y (p i) (q i) (b i)) hn
     have he:(fun i=> -(b i))=(fun i=>(-1:K)*b i):=by funext i;grind
     rw[he,sumV_mul_left] at hsum
     change -1*S≤sumV (fun i=>objective y (p i) (q i) (b i)) at hsum
     have hlow:=OrderedRing.mul_le_mul_of_nonneg_left hsum (by grind:0≤eps)
     have hew:(fun i=>w i*objective y (p i) (q i) (b i))=
       (fun i=>a i*objective y (p i) (q i) (b i)+eps*objective y (p i) (q i) (b i)):=by funext i;unfold w;grind
     rw[hew,sum_add,sumV_mul_left] at hy
     have hprod:eps*(2*(S+1))=r:=by unfold eps;grind
     grind
#print axioms SmartNetworkFeasible.exact_finite_weighted_feasibility
def coordIndex {V d:Nat}(i:Fin V)(k:Fin d):Fin (V*d):=
 ⟨i.val*d+k.val,by
   have h1:=Nat.mul_le_mul_right d (show i.val+1≤V by omega)
   rw[Nat.add_mul] at h1
   simp only[Nat.one_mul] at h1
   have:=k.isLt
   omega⟩
def vIndex {V d:Nat}(j:Fin (V*d)):Fin V:=⟨j.val/d,by
 have hd:0<d:=by
   have hlt:=j.isLt
   by_cases h:d=0
   · simp[h] at hlt
   · omega
 exact (Nat.div_lt_iff_lt_mul hd).mpr j.isLt⟩
def dIndex {V d:Nat}(j:Fin (V*d)):Fin d:=⟨j.val%d,by
 have hd:0<d:=by
   have hlt:=j.isLt
   by_cases h:d=0
   · simp[h] at hlt
   · omega
 exact Nat.mod_lt _ hd⟩
theorem vIndex_coord {V d:Nat}(i:Fin V)(k:Fin d):vIndex (coordIndex i k)=i:=by
 apply Fin.ext
 change (i.val*d+k.val)/d=i.val
 have hd:0<d:=by have:=k.isLt;omega
 rw[Nat.mul_comm i.val d,Nat.add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt k.isLt,Nat.zero_add]
theorem dIndex_coord {V d:Nat}(i:Fin V)(k:Fin d):dIndex (coordIndex i k)=k:=by
 apply Fin.ext
 change (i.val*d+k.val)%d=k.val
 rw[Nat.mul_comm i.val d,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
def packValues {V d:Nat}(v:Fin V→Vec (K:=K) d):Vec (K:=K) (V*d):=fun j=>v (vIndex j) (dIndex j)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem pack_coord {V d:Nat}(v:Fin V→Vec (K:=K) d)(i:Fin V)(k:Fin d):packValues v (coordIndex i k)=v i k:=by
 unfold packValues;rw[vIndex_coord,dIndex_coord]
noncomputable def graphCoord {V d:Nat}(fixed:Fin V→Prop)(f:Fin V→Vec (K:=K) d)(i:Fin V)(k:Fin d):Coordinate (K:=K) (V*d):=by
 classical
 exact if fixed i then .fixed (f i k) else .free (coordIndex i k)
noncomputable def valuesOf {V d:Nat}(fixed:Fin V→Prop)(f:Fin V→Vec (K:=K) d)(x:Vec (K:=K) (V*d)):Fin V→Vec (K:=K) d:=
 fun i k=>eval x (graphCoord fixed f i k)
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem values_fixed {V d:Nat}(fixed:Fin V→Prop)(f:Fin V→Vec (K:=K) d)(x:Vec (K:=K) (V*d)):
 ∀i,fixed i→valuesOf fixed f x i=f i:=by
 classical
 intro i hi
 funext k
 unfold valuesOf graphCoord
 rw[if_pos hi]
 rfl
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem values_pack {V d:Nat}(fixed:Fin V→Prop)(f v:Fin V→Vec (K:=K) d)(hf:∀i,fixed i→v i=f i):
 valuesOf fixed f (packValues v)=v:=by
 classical
 funext i k
 unfold valuesOf graphCoord
 by_cases hi:fixed i
 · rw[if_pos hi];change f i k=v i k;rw[hf i hi]
 · rw[if_neg hi];exact pack_coord v i k
theorem graph_fixed_bound {V d:Nat}(fixed:Fin V→Prop)(f:Fin V→Vec (K:=K) d):
 ∃A:K,0<A∧∀i k,fixedBound (-A) A (graphCoord fixed f i k):=by
 classical
 let S:=sumV (fun i=>sumV (fun k=>f i k*f i k))
 have hS:0≤S:=sumV_nonneg _ (fun i=>sumV_nonneg _ (fun k=>sq_nonneg _))
 let A:=S+1
 have hA:0<A:=by unfold A;grind
 refine ⟨A,hA,?_⟩
 intro i k
 unfold graphCoord
 by_cases hi:fixed i
 · rw[if_pos hi]
   change -A≤f i k∧f i k≤A
   have h1:=sumV_coord_le (fun k=>f i k*f i k) (fun k=>sq_nonneg _) k
   have h2:=sumV_coord_le (fun i=>sumV (fun k=>f i k*f i k)) (fun i=>sumV_nonneg _ (fun k=>sq_nonneg _)) i
   change sumV (fun k=>f i k*f i k)≤S at h2
   have hsq:f i k*f i k≤A*A:=by unfold A;have:=sq_nonneg S;grind
   have h1:=sq_le_sign (f i k) A (by grind) hsq
   have h2:=sq_le_sign (-(f i k)) A (by grind) (by grind)
   grind
 · rw[if_neg hi];trivial
def reweight {V m:Nat}(G:Network (K:=K) V m)(w:Fin m→K):Network (K:=K) V m:=
 {G with weight:=w}
theorem actual_network_weighted_feasibility [CompleteOrder K] {V d m:Nat}(G:Network (K:=K) V (m+1))
 (fixed:Fin V→Prop)(f:Fin V→Vec (K:=K) d)(b:Fin (m+1)→K)(hb:∀i,0≤b i):
 (∃v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f i)∧∀e,distSq (v (G.src e)) (v (G.dst e))≤b e)↔
 (∀w:Fin (m+1)→K,(∀i,0<w i)→∃v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f i)∧vectorEnergy (reweight G w) v≤sumV (fun i=>w i*b i)):=by
 let p:=fun e k=>graphCoord fixed f (G.src e) k
 let q:=fun e k=>graphCoord fixed f (G.dst e) k
 obtain ⟨A,hA,hbound⟩:=graph_fixed_bound fixed f
 have hObj:∀(x:Vec (K:=K) (V*d)) (e:Fin (m+1)),objective x (p e) (q e) (b e)=distSq (valuesOf fixed f x (G.src e)) (valuesOf fixed f x (G.dst e))-b e:=fun _ _=>rfl
 have hwEq:∀x w,sumV (fun e=>w e*objective x (p e) (q e) (b e))=
   vectorEnergy (reweight G w) (valuesOf fixed f x)-sumV (fun e=>w e*b e):=by
   intro x w
   unfold vectorEnergy reweight
   rw[←sum_sub]
   congr 1
   funext e
   rw[hObj];grind
 have he:=exact_finite_weighted_feasibility p q b hb (-A) A (by grind) (fun e i=>hbound (G.src e) i) (fun e i=>hbound (G.dst e) i)
 constructor
 · rintro ⟨v,hv,hB⟩ w hw
   have hvp:=values_pack fixed f v hv
   have hobj:∀e,objective (packValues v) (p e) (q e) (b e)≤0:=by
     intro e;rw[hObj,hvp];have:=hB e;grind
   obtain ⟨x,hx⟩:=he.mp ⟨packValues v,hobj⟩ w hw
   rw[hwEq] at hx
   exact ⟨valuesOf fixed f x,values_fixed fixed f x,by grind⟩
 · intro hW
   have hweights:∀w:Fin (m+1)→K,(∀i,0<w i)→∃x,sumV (fun i=>w i*objective x (p i) (q i) (b i))≤0:=by
     intro w hw
     obtain ⟨v,hv,hve⟩:=hW w hw
     refine ⟨packValues v,?_⟩
     rw[hwEq,values_pack fixed f v hv]
     grind
   obtain ⟨x,hx⟩:=he.mpr hweights
   refine ⟨valuesOf fixed f x,values_fixed fixed f x,?_⟩
   intro e
   have hh:=hx e
   rw[hObj] at hh
   grind
#print axioms SmartNetworkFeasible.actual_network_weighted_feasibility
theorem actual_weighted_balls_iff_edge_feasible [CompleteOrder K] {V d m:Nat}(G:Network (K:=K) V (m+1))
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(p:Fin V)(hp:¬G.bdry p)(f:Fin V→Vec (K:=K) d)
 (b:Fin (m+1)→K)(hb:∀i,0≤b i):
 ∃(h:(Fin (m+1)→K)→Fin V→Vec (K:=K) d)(R:(Fin (m+1)→K)→K),
 (∀w,(∀e,0<w e)→0<R w∧(∀i,G.bdry i→h w i=f i)∧
   (∀v,(∀i,G.bdry i→v i=f i)→vectorEnergy (reweight G w) (h w)≤vectorEnergy (reweight G w) v))∧
 ∀z:Vec (K:=K) d,
 (∃v:Fin V→Vec (K:=K) d,(∀i,G.bdry i→v i=f i)∧v p=z∧∀e,distSq (v (G.src e)) (v (G.dst e))≤b e)↔
 (∀w,(∀e,0<w e)→Ball (h w p) ((sumV (fun e=>w e*b e)-vectorEnergy (reweight G w) (h w))*R w) z):=by
 classical
 have hc':∀w i,∃j,(reweight G w).bdry j∧Reach (reweight G w) i j:=by
   intro w i
   obtain ⟨j,hj,hr⟩:=hc i
   refine ⟨j,hj,?_⟩
   clear hj
   induction hr with
   | refl=>exact Reach.refl _
   | forward l k e hs ht _ ih=>exact Reach.forward _ _ _ e hs ht ih
   | backward l k e hs ht _ ih=>exact Reach.backward _ _ _ e hs ht ih
 have hball:∀w:Fin (m+1)→K,(∀e,0<w e)→∃h R,0<R∧(∀i,G.bdry i→h i=f i)∧
  (∀v,(∀i,G.bdry i→v i=f i)→vectorEnergy (reweight G w) h≤vectorEnergy (reweight G w) v)∧
  ∀z B,(∃v,(∀i,G.bdry i→v i=f i)∧v p=z∧vectorEnergy (reweight G w) v≤B)↔distSq z (h p)≤(B-vectorEnergy (reweight G w) h)*R:=by
   intro w hw
   exact network_ball_membership (reweight G w) hw (hc' w) p hp f
 let h:=fun w=>if hw:∀e,0<w e then Classical.choose (hball w hw) else f
 let R:=fun w=>if hw:∀e,0<w e then Classical.choose (Classical.choose_spec (hball w hw)) else 1
 have hs:∀w,(∀e,0<w e)→0<R w∧(∀i,G.bdry i→h w i=f i)∧
  (∀v,(∀i,G.bdry i→v i=f i)→vectorEnergy (reweight G w) (h w)≤vectorEnergy (reweight G w) v)∧
  ∀z B,(∃v,(∀i,G.bdry i→v i=f i)∧v p=z∧vectorEnergy (reweight G w) v≤B)↔distSq z (h w p)≤(B-vectorEnergy (reweight G w) (h w))*R w:=by
   intro w hw
   unfold h R
   rw[dif_pos hw,dif_pos hw]
   exact Classical.choose_spec (Classical.choose_spec (hball w hw))
 refine ⟨h,R,(fun w hw=>⟨(hs w hw).1,(hs w hw).2.1,(hs w hw).2.2.1⟩),?_⟩
 intro z
 let fixed:=fun i=>G.bdry i∨i=p
 let f':=fun i=>if i=p then z else f i
 have hfix:∀v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f' i)↔(∀i,G.bdry i→v i=f i)∧v p=z:=by
   intro v
   constructor
   · intro hv
     refine ⟨?_,?_⟩
     · intro i hi
       have hh:=hv i (Or.inl hi)
       have hne:i≠p:=by intro he;subst i;exact hp hi
       unfold f' at hh;rw[if_neg hne] at hh;exact hh
     · have hh:=hv p (Or.inr rfl)
       unfold f' at hh;rw[if_pos rfl] at hh;exact hh
   · rintro ⟨hv,hvp⟩ i hi
     by_cases he:i=p
     · subst i;unfold f';rw[if_pos rfl];exact hvp
     · unfold f';rw[if_neg he]
       exact hv i (hi.resolve_right he)
 constructor
 · rintro ⟨v,hv,hvp,hve⟩ w hw
   have hfixed:∀i,fixed i→v i=f' i:=(hfix v).mpr ⟨hv,hvp⟩
   have hwfeas:∃v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f' i)∧vectorEnergy (reweight G w) v≤sumV (fun e=>w e*b e):=
     (actual_network_weighted_feasibility G fixed f' b hb).mp ⟨v,hfixed,hve⟩ w hw
   obtain ⟨v',hv',hve'⟩:=hwfeas
   obtain ⟨hb',hp'⟩:=(hfix v').mp hv'
   exact ((hs w hw).2.2.2 z _).mp ⟨v',hb',hp',hve'⟩
 · intro hW
   have hwfeas:∀w:Fin (m+1)→K,(∀i,0<w i)→∃v:Fin V→Vec (K:=K) d,(∀i,fixed i→v i=f' i)∧vectorEnergy (reweight G w) v≤sumV (fun i=>w i*b i):=by
     intro w hw
     obtain ⟨v,hvb,hvp,hve⟩:=((hs w hw).2.2.2 z _).mpr (hW w hw)
     exact ⟨v,(hfix v).mpr ⟨hvb,hvp⟩,hve⟩
   obtain ⟨v,hv,hve⟩:=(actual_network_weighted_feasibility G fixed f' b hb).mpr hwfeas
   obtain ⟨hb',hp'⟩:=(hfix v).mp hv
   exact ⟨v,hb',hp',hve⟩
#print axioms SmartNetworkFeasible.actual_weighted_balls_iff_edge_feasible
end Field
end SmartNetworkFeasible
