
import R141CentroidSymmetricCore
namespace R141AffineFrame
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Admissible R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def unitV {d:Nat}(i:Fin d):V (K:=K) d:=fun j=>if j=i then 1 else 0
def VecSum {m n:Nat}(f:Fin m→V (K:=K) n):V (K:=K) n:=fun j=>sumV (fun i=>f i j)
def Linear {m n:Nat}(T:V (K:=K) m→V (K:=K) n):Prop:=
 (∀x y,T (add x y)=add (T x) (T y))∧(∀c x,T (scale c x)=scale c (T x))
def LinearScalar {n:Nat}(T:V (K:=K) n→K):Prop:=
 (∀x y,T (add x y)=T x+T y)∧(∀c x,T (scale c x)=c*T x)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unit_sum {d:Nat}(i:Fin d)(a:V (K:=K) d):
 sumV (fun j=>unitV (K:=K) i j*a j)=a i:=by
 induction d with
 |zero=>exact Fin.elim0 i
 |succ d ih=>
   refine Fin.lastCases ?_ (fun k=>?_) i
   · simp only[sumV,unitV]
     have hz:(fun j:Fin d=>(if j.castSucc=Fin.last d then (1:K) else 0)*a j.castSucc)=(fun _=>0):=by
       funext j
       rw[if_neg (by intro h;have hh:=congrArg Fin.val h;change j.val=d at hh;omega)];grind
     rw[hz,sum_zero]
     simp;grind
   · simp only[sumV]
     have he:(fun j:Fin d=>unitV k.castSucc j.castSucc*a j.castSucc)=(fun j=>unitV k j*a j.castSucc):=by
       funext j;unfold unitV
       by_cases h:j=k
       · subst j;simp
       · have hh:j.castSucc≠k.castSucc:=fun e=>h (Fin.castSucc_inj.mp e)
         rw[if_neg hh,if_neg h]
     rw[he,ih]
     unfold unitV
     have hh:Fin.last d≠k.castSucc:=by intro h;have hh:=congrArg Fin.val h;change d=k.val at hh;omega
     rw[if_neg hh];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem VecSum_succ {m n:Nat}(f:Fin (m+1)→V (K:=K) n):
 VecSum f=add (VecSum (fun i=>f i.castSucc)) (f (Fin.last m)):=by
 funext j;rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_zero {m n:Nat}(T:V (K:=K) m→V (K:=K) n)(h:Linear T):T zeroV=zeroV:=by
 have he:scale (0:K) (zeroV:V (K:=K) m)=zeroV:=by funext i;unfold scale zeroV;grind
 have hh:=h.2 0 zeroV
 rw[he] at hh
 rw[hh]
 funext i;unfold scale zeroV;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_vecSum {m n p:Nat}(T:V (K:=K) n→V (K:=K) p)(h:Linear T)(f:Fin m→V (K:=K) n):
 T (VecSum f)=VecSum (fun i=>T (f i)):=by
 induction m with
 |zero=>
   have he:VecSum f=zeroV:=by funext j;rfl
   have he2:VecSum (fun i=>T (f i))=zeroV:=by funext j;rfl
   rw[he,he2,linear_zero T h]
 |succ m ih=>
   rw[VecSum_succ,h.1,ih,VecSum_succ]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem coordinate_expansion {n:Nat}(x:V (K:=K) n):
 VecSum (fun i=>scale (x i) (unitV i))=x:=by
 funext j
 unfold VecSum scale
 have h:(fun i=>x i*unitV i j)=(fun i=>unitV j i*x i):=by
   funext i;unfold unitV
   by_cases he:i=j
   · subst i;simp;grind
   · rw[if_neg (fun h=>he h.symm),if_neg he];grind
 rw[h,unit_sum]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_column_expansion {m n:Nat}(T:V (K:=K) m→V (K:=K) n)(h:Linear T)(x:V (K:=K) m):
 T x=VecSum (fun i=>scale (x i) (T (unitV i))):=by
 calc
   T x=T (VecSum (fun i=>scale (x i) (unitV i))):=congrArg T (coordinate_expansion x).symm
   _=VecSum (fun i=>T (scale (x i) (unitV i))):=linear_vecSum T h _
   _=VecSum (fun i=>scale (x i) (T (unitV i))) := by congr 1;funext i;rw[h.2]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_scalar_zero {n:Nat}(T:V (K:=K) n→K)(h:LinearScalar T):T zeroV=0:=by
 have he:scale (0:K) (zeroV:V (K:=K) n)=zeroV:=by funext i;unfold scale zeroV;grind
 have hh:=h.2 0 zeroV
 rw[he] at hh;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_scalar_sum {m n:Nat}(T:V (K:=K) n→K)(h:LinearScalar T)(f:Fin m→V (K:=K) n):
 T (VecSum f)=sumV (fun i=>T (f i)):=by
 induction m with
 |zero=>
   have he:VecSum f=zeroV:=by funext j;rfl
   rw[he,linear_scalar_zero T h];rfl
 |succ m ih=>rw[VecSum_succ,h.1,ih];rfl
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_scalar_dot {n:Nat}(T:V (K:=K) n→K)(h:LinearScalar T)(x:V (K:=K) n):
 T x=dot (fun i=>T (unitV i)) x:=by
 calc
   T x=T (VecSum (fun i=>scale (x i) (unitV i))):=congrArg T (coordinate_expansion x).symm
   _=sumV (fun i=>T (scale (x i) (unitV i))):=linear_scalar_sum T h _
   _=dot (fun i=>T (unitV i)) x:=by unfold dot;congr 1;funext i;rw[h.2];grind
structure Frame (d:Nat) where
 synth:V (K:=K) d→V (K:=K) d
 coord:V (K:=K) d→V (K:=K) d
 synth_lin:Linear synth
 coord_lin:Linear coord
 inverse_left:∀x,coord (synth x)=x
 inverse_right:∀x,synth (coord x)=x
def MaxLinear {d:Nat}(S:V (K:=K) d→Prop):Prop:=
 ∀f:V (K:=K) d→K,LinearScalar f→∃x,S x∧∀y,S y→f y≤f x
def ContainsBox {d:Nat}(c:K)(S:V (K:=K) d→Prop):Prop:=∀x,(∀i,Bound c (x i))→S x
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_linear {d:Nat}(u:V (K:=K) d):LinearScalar (dot u):=
 ⟨dot_add u,fun a x=>dot_scale u x a⟩
theorem shape_max_linear {A:Type}{d:Nat}(sup:SupExists (K:=K))(normal:A→V (K:=K) d)(off:A→K)(g:V (K:=K) d)
 (R:K)(hR:0≤R)(hBody:Box R (Body normal off))(hg:Body normal off g):MaxLinear (Shape normal off g):=by
 intro f hf
 obtain ⟨x,hx,hM⟩:=shape_support_max sup normal off g (fun i=>f (unitV i)) R hR hBody hg
 exact ⟨x,hx,fun y hy=>by rw[linear_scalar_dot f hf y,linear_scalar_dot f hf x];exact hM y hy⟩
end R141AffineFrame
#print axioms R141AffineFrame.linear_column_expansion
#print axioms R141AffineFrame.linear_scalar_dot

namespace R141AffineFrame
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Admissible R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def joinV {d:Nat}(a:K)(x:V (K:=K) d):V (K:=K) (d+1):=Fin.cases a x
def tailV {d:Nat}(x:V (K:=K) (d+1)):V (K:=K) d:=fun i=>x i.succ
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
@[simp] theorem join_head {d:Nat}(a:K)(x:V (K:=K) d):joinV a x 0=a:=rfl
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
@[simp] theorem join_tail {d:Nat}(a:K)(x:V (K:=K) d)(i:Fin d):joinV a x i.succ=x i:=rfl
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem vec_head_tail_ext {d:Nat}(x y:V (K:=K) (d+1))(h0:x 0=y 0)(h:tailV x=tailV y):x=y:=by
 funext i
 refine Fin.cases h0 (fun j=>congrFun h j) i
def project {d:Nat}(p x:V (K:=K) (d+1)):V (K:=K) d:=fun i=>x i.succ-(x 0*(p 0)⁻¹)*p i.succ
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem project_linear {d:Nat}(p:V (K:=K) (d+1)):Linear (project p):=by
 constructor
 · intro x y;funext i;unfold project add;grind
 · intro c x;funext i;unfold project scale;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem project_self {d:Nat}(p:V (K:=K) (d+1))(hp:p 0≠0):project p p=zeroV:=by
 funext i;unfold project zeroV;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem project_join_zero {d:Nat}(p:V (K:=K) (d+1))(x:V (K:=K) d):
 project p (joinV 0 x)=x:=by
 funext i;unfold project;rw[join_head,join_tail];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem head_project_injective {d:Nat}(p x y:V (K:=K) (d+1))(h0:x 0=y 0)(hp:project p x=project p y):x=y:=by
 apply vec_head_tail_ext x y h0
 funext i
 have h:=congrFun hp i
 unfold project at h
 unfold tailV;grind
def liftSum {d n:Nat}(v:Fin d→V (K:=K) n)(c:V (K:=K) d):V (K:=K) n:=VecSum (fun i=>scale (c i) (v i))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_sum_linear {d n:Nat}(v:Fin d→V (K:=K) n):Linear (liftSum v):=by
 constructor
 · intro x y;funext j;unfold liftSum VecSum scale add
   have e:(fun i=>(x i+y i)*v i j)=(fun i=>x i*v i j+y i*v i j):=by funext i;grind
   rw[e,sumV_add]
 · intro c x;funext j;unfold liftSum VecSum scale
   have e:(fun i=>c*x i*v i j)=(fun i=>c*(x i*v i j)):=by funext i;grind
   rw[e,sumV_scale]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_sum_unit {d n:Nat}(v:Fin d→V (K:=K) n)(i:Fin d):liftSum v (unitV i)=v i:=by
 funext j
 exact unit_sum i (fun k=>v k j)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem project_lift_sum {d:Nat}(p:V (K:=K) (d+1))(F:Frame (K:=K) d)(v:Fin d→V (K:=K) (d+1))
 (h:∀i,project p (v i)=F.synth (unitV i))(c:V (K:=K) d):
 project p (liftSum v c)=F.synth c:=by
 unfold liftSum
 rw[linear_vecSum _ (project_linear p),linear_column_expansion _ F.synth_lin c]
 congr 1;funext i
 rw[(project_linear p).2,h i]
noncomputable def extendSynth {d:Nat}(p:V (K:=K) (d+1))(v:Fin d→V (K:=K) (d+1))(x:V (K:=K) (d+1)):V (K:=K) (d+1):=
 add (scale (x 0) p) (liftSum v (tailV x))
noncomputable def extendCoord {d:Nat}(p:V (K:=K) (d+1))(F:Frame (K:=K) d)(v:Fin d→V (K:=K) (d+1))(x:V (K:=K) (d+1)):V (K:=K) (d+1):=
 let c:=F.coord (project p x)
 joinV ((x 0-liftSum v c 0)*(p 0)⁻¹) c
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extend_synth_linear {d:Nat}(p:V (K:=K) (d+1))(v:Fin d→V (K:=K) (d+1)):Linear (extendSynth p v):=by
 constructor
 · intro x y
   have e:tailV (add x y)=add (tailV x) (tailV y):=rfl
   unfold extendSynth
   rw[e,(lift_sum_linear v).1]
   funext i;unfold add scale;grind
 · intro c x
   have e:tailV (scale c x)=scale c (tailV x):=rfl
   unfold extendSynth
   rw[e,(lift_sum_linear v).2]
   funext i;unfold add scale;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extend_coord_linear {d:Nat}(p:V (K:=K) (d+1))(F:Frame (K:=K) d)(v:Fin d→V (K:=K) (d+1)):Linear (extendCoord p F v):=by
 constructor
 · intro x y
   unfold extendCoord
   dsimp only
   rw[(project_linear p).1,F.coord_lin.1,(lift_sum_linear v).1]
   apply vec_head_tail_ext
   · rw[join_head];unfold add;rw[join_head,join_head];grind
   · funext i;unfold tailV;rw[join_tail];unfold add;rw[join_tail,join_tail]
 · intro a x
   unfold extendCoord
   dsimp only
   rw[(project_linear p).2,F.coord_lin.2,(lift_sum_linear v).2]
   apply vec_head_tail_ext
   · rw[join_head];unfold scale;rw[join_head];grind
   · funext i;unfold tailV;rw[join_tail];unfold scale;rw[join_tail]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem proj_extend_synth {d:Nat}(p:V (K:=K) (d+1))(F:Frame (K:=K) d)(v:Fin d→V (K:=K) (d+1))
 (hp:p 0≠0)(h:∀i,project p (v i)=F.synth (unitV i))(x:V (K:=K) (d+1)):
 project p (extendSynth p v x)=F.synth (tailV x):=by
 unfold extendSynth
 rw[(project_linear p).1,(project_linear p).2,project_self p hp,project_lift_sum p F v h]
 funext i;unfold add scale zeroV;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extend_inverse_left {d:Nat}(p:V (K:=K) (d+1))(F:Frame (K:=K) d)(v:Fin d→V (K:=K) (d+1))
 (hp:p 0≠0)(h:∀i,project p (v i)=F.synth (unitV i))(x:V (K:=K) (d+1)):
 extendCoord p F v (extendSynth p v x)=x:=by
 unfold extendCoord
 dsimp only
 rw[proj_extend_synth p F v hp h,F.inverse_left]
 apply vec_head_tail_ext
 · rw[join_head]
   unfold extendSynth add scale;grind
 · funext i;unfold tailV;rw[join_tail]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extend_inverse_right {d:Nat}(p:V (K:=K) (d+1))(F:Frame (K:=K) d)(v:Fin d→V (K:=K) (d+1))
 (hp:p 0≠0)(h:∀i,project p (v i)=F.synth (unitV i))(x:V (K:=K) (d+1)):
 extendSynth p v (extendCoord p F v x)=x:=by
 let c:=F.coord (project p x)
 let q:=extendCoord p F v x
 have htail:tailV q=c:=by funext i;unfold q extendCoord tailV;rw[join_tail]
 apply head_project_injective p
 · unfold extendSynth add scale
   change q 0*p 0+liftSum v (tailV q) 0=x 0
   rw[htail]
   have hh:q 0=(x 0-liftSum v c 0)*(p 0)⁻¹:=by unfold q extendCoord;rw[join_head]
   rw[hh];grind
 · rw[proj_extend_synth p F v hp h]
   change F.synth (tailV q)=project p x
   rw[htail];exact F.inverse_right _
end R141AffineFrame
#print axioms R141AffineFrame.extend_inverse_left
#print axioms R141AffineFrame.extend_inverse_right

namespace R141AffineFrame
open Lean.Grind R141PoissonSeries R141Determinant R141PoissonAnalytic R141Admissible R141HullContinuity R141WetUpper R141GreedyCapPacking SmartRealCompactness SmartSupConvolution R141Polar R141Packing R141CapNet
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast
def Image {m n:Nat}(T:V (K:=K) m→V (K:=K) n)(S:V (K:=K) m→Prop)(y:V (K:=K) n):Prop:=∃x,S x∧T x=y
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_image_symmetric {m n:Nat}(T:V (K:=K) m→V (K:=K) n)(hL:Linear T)(S:V (K:=K) m→Prop)(hS:Symmetric S):
 Symmetric (Image T S):=by
 intro y hy
 obtain ⟨x,hx,rfl⟩:=hy
 refine ⟨neg x,hS x hx,?_⟩
 have e:neg x=scale (-1) x:=by funext i;unfold neg scale;grind
 rw[e,hL.2]
 funext i;unfold scale neg;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem linear_image_max {m n:Nat}(T:V (K:=K) m→V (K:=K) n)(hL:Linear T)(S:V (K:=K) m→Prop)(hS:MaxLinear S):
 MaxLinear (Image T S):=by
 intro f hf
 have hComp:LinearScalar (fun x=>f (T x)):=by
   constructor
   · intro x y;change f (T (add x y))=f (T x)+f (T y);rw[hL.1,hf.1]
   · intro a x;change f (T (scale a x))=a*f (T x);rw[hL.2,hf.2]
 obtain ⟨x,hx,hm⟩:=hS _ hComp
 refine ⟨T x,⟨x,hx,rfl⟩,?_⟩
 intro y hy
 obtain ⟨z,hz,rfl⟩:=hy
 exact hm z hz
theorem project_contains_box {d:Nat}(p:V (K:=K) (d+1))(S:V (K:=K) (d+1)→Prop)(δ:K)(hδ:0≤δ)
 (hBox:ContainsBox δ S):ContainsBox δ (Image (project p) S):=by
 intro x hx
 refine ⟨joinV 0 x,hBox _ ?_,project_join_zero p x⟩
 intro i
 refine Fin.cases ?_ (fun j=>?_) i
 · rw[join_head];unfold Bound;grind
 · rw[join_tail];exact hx j
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unit_zero_tail {d:Nat}:tailV (unitV (K:=K) (0:Fin (d+1)))=zeroV:=by
 funext j;unfold tailV unitV zeroV
 have h:j.succ≠(0:Fin (d+1)):=by intro h;have hh:=congrArg Fin.val h;change j.val+1=0 at hh;omega
 rw[if_neg h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unit_succ_tail {d:Nat}(i:Fin d):tailV (unitV (K:=K) i.succ)=unitV i:=by
 funext j;unfold tailV unitV
 by_cases h:j=i
 · subst j;simp
 · rw[if_neg (fun e=>h (Fin.succ_inj.mp e)),if_neg h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem unit_succ_head {d:Nat}(i:Fin d):unitV (K:=K) i.succ 0=0:=by
 unfold unitV
 have h:(0:Fin (d+1))≠i.succ:=by intro h;have hh:=congrArg Fin.val h;change 0=i.val+1 at hh;omega
 rw[if_neg h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extend_primal_zero {d:Nat}(p:V (K:=K) (d+1))(v:Fin d→V (K:=K) (d+1)):
 extendSynth p v (unitV 0)=p:=by
 unfold extendSynth
 rw[unit_zero_tail,linear_zero _ (lift_sum_linear v)]
 have h:unitV (K:=K) (0:Fin (d+1)) 0=1:=by simp[unitV]
 rw[h]
 funext i;unfold add scale zeroV;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem extend_primal_succ {d:Nat}(p:V (K:=K) (d+1))(v:Fin d→V (K:=K) (d+1))(i:Fin d):
 extendSynth p v (unitV i.succ)=v i:=by
 unfold extendSynth
 rw[unit_succ_tail,lift_sum_unit,unit_succ_head]
 funext j;unfold add scale;grind
def coeffBound : Nat→K
 |0=>1
 |d+1=>1+(d:K)*coeffBound d
theorem coeff_nonnegative (d:Nat):0≤(coeffBound d:K):=by
 induction d with
 |zero=>unfold coeffBound;grind
 |succ d ih=>
   have h:=OrderedRing.mul_nonneg (R141AdmissibleCoupling.nat_nonneg d) ih
   unfold coeffBound;grind
theorem coeff_mono (d:Nat):coeffBound d≤(coeffBound (d+1):K):=by
 cases d with
 |zero=>unfold coeffBound;grind
 |succ d=>
   have h:=R141AdmissibleCoupling.nat_nonneg (K:=K) d
   have hd:1≤((d+1:Nat):K):=by grind
   have hm:=OrderedRing.mul_le_mul_of_nonneg_right hd (coeff_nonnegative (K:=K) (d+1))
   change coeffBound (d+1)≤1+((d+1:Nat):K)*coeffBound (d+1)
   grind

theorem frame_exists (d:Nat)(S:V (K:=K) d→Prop)(δ:K)(hδ:0<δ)
 (hs:Symmetric S)(hBox:ContainsBox δ S)(hMax:MaxLinear S):
 ∃F:Frame (K:=K) d,(∀i,S (F.synth (unitV i)))∧(∀x,S x→∀i,Bound (coeffBound d) (F.coord x i)):=by
 classical
 induction d with
 |zero=>
   let F:Frame (K:=K) 0:={
     synth:=id,coord:=id,
     synth_lin:=⟨fun _ _=>rfl,fun _ _=>rfl⟩,
     coord_lin:=⟨fun _ _=>rfl,fun _ _=>rfl⟩,
     inverse_left:=fun _=>rfl,inverse_right:=fun _=>rfl}
   exact ⟨F,fun i=>Fin.elim0 i,fun _ _ i=>Fin.elim0 i⟩
 |succ d ih=>
   have hHead:LinearScalar (fun x:V (K:=K) (d+1)=>x 0):=⟨fun _ _=>rfl,fun _ _=>rfl⟩
   obtain ⟨p,hp,hpmax⟩:=hMax _ hHead
   let e:=joinV δ (zeroV:V (K:=K) d)
   have he:S e:=hBox _ (by
     intro i
     refine Fin.cases ?_ (fun j=>?_) i
     · unfold e;rw[join_head];unfold Bound;grind
     · unfold e;rw[join_tail];unfold zeroV Bound;grind)
   have hpδ:δ≤p 0:=by have h:=hpmax e he;unfold e at h;rw[join_head] at h;exact h
   have hp0:0<p 0:=by grind
   have hpne:p 0≠0:=by grind
   have hpB:∀x,S x→Bound (p 0) (x 0):=by
     intro x hx
     have hu:=hpmax x hx
     have hl:=hpmax (neg x) (hs x hx)
     unfold neg at hl
     unfold Bound;grind
   let T:=Image (project p) S
   have hTs:Symmetric T:=linear_image_symmetric _ (project_linear p) S hs
   have hTB:ContainsBox δ T:=project_contains_box p S δ (by grind) hBox
   have hTM:MaxLinear T:=linear_image_max _ (project_linear p) S hMax
   obtain ⟨F,hF,hm⟩:=ih T hTs hTB hTM
   have hv:∀i,∃x,S x∧project p x=F.synth (unitV i):=hF
   let v:=fun i=>Classical.choose (hv i)
   have hvS:∀i,S (v i):=fun i=>(Classical.choose_spec (hv i)).1
   have hvT:∀i,project p (v i)=F.synth (unitV i):=fun i=>(Classical.choose_spec (hv i)).2
   let FF:Frame (K:=K) (d+1):={
     synth:=extendSynth p v,coord:=extendCoord p F v,
     synth_lin:=extend_synth_linear p v,coord_lin:=extend_coord_linear p F v,
     inverse_left:=extend_inverse_left p F v hpne hvT,
     inverse_right:=extend_inverse_right p F v hpne hvT}
   refine ⟨FF,?_,?_⟩
   · intro i
     refine Fin.cases ?_ (fun j=>?_) i
     · change S (extendSynth p v (unitV 0));rw[extend_primal_zero];exact hp
     · change S (extendSynth p v (unitV j.succ));rw[extend_primal_succ];exact hvS j
   · intro x hx i
     let c:=F.coord (project p x)
     have hc:∀j,Bound (coeffBound d) (c j):=hm _ ⟨x,hx,rfl⟩
     have hi:0<(p 0)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hp0
     have hinv:Bound (p 0)⁻¹ (p 0)⁻¹:=by unfold Bound;grind
     have hdiv:∀y,S y→Bound 1 (y 0*(p 0)⁻¹):=by
       intro y hy
       have h:=bounded_mul _ _ _ _ (hpB y hy) hinv
       have e:p 0*(p 0)⁻¹=1:=Field.mul_inv_cancel hpne
       change Bound (p 0*(p 0)⁻¹) _ at h
       rwa[e] at h
     have hsum:Bound ((d:K)*coeffBound d) (sumV (fun j=>c j*(v j 0*(p 0)⁻¹))):=by
       apply bounded_sum
       intro j
       have h:=bounded_mul _ _ _ _ (hc j) (hdiv (v j) (hvS j))
       exact bound_relax _ _ _ h (by grind)
     have hh:=bound_sub _ _ _ _ (hdiv x hx) hsum
     have hsumEq:liftSum v c 0*(p 0)⁻¹=sumV (fun j=>c j*(v j 0*(p 0)⁻¹)):=by
       unfold liftSum VecSum scale
       have e:(fun j=>c j*(v j 0*(p 0)⁻¹))=(fun j=>(p 0)⁻¹*(c j*v j 0)):=by funext j;grind
       rw[e,sumV_scale];grind
     have hEq:x 0*(p 0)⁻¹-sumV (fun j=>c j*(v j 0*(p 0)⁻¹))=(x 0-liftSum v c 0)*(p 0)⁻¹:=by rw[←hsumEq];grind
     rw[hEq] at hh
     refine Fin.cases ?_ (fun j=>?_) i
     · change Bound (coeffBound (d+1)) (extendCoord p F v x 0)
       unfold extendCoord
       rw[join_head]
       exact hh
     · change Bound (coeffBound (d+1)) (extendCoord p F v x j.succ)
       unfold extendCoord
       rw[join_tail]
       exact bound_relax _ _ _ (hc j) (coeff_mono d)
end R141AffineFrame
#print axioms R141AffineFrame.frame_exists

