import VuDetTriangular
namespace VuDetSimilarity
open VuDetWords VuDetRows VuDetAlt VuDetUnique VuDetNormalize VuDetMultiply VuDetTriangular Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
def act {X:Type}(cols:List X)(M:X→X→K)(v:X→K):X→K:=fun i=>(cols.map (fun j=>M i j*v j)).sum
theorem sum_swap {X Y:Type}(xs:List X)(ys:List Y)(f:X→Y→K):
 (xs.map (fun x=>(ys.map (f x)).sum)).sum=(ys.map (fun y=>(xs.map (fun x=>f x y)).sum)).sum:=by
 induction xs with
 |nil=>
   change 0=(ys.map (fun _=>(0:K))).sum
   induction ys with
   |nil=>rfl
   |cons y ys ih=>simp only[List.map_cons,List.sum_cons];grind
 |cons x xs ih=>
   simp only[List.map_cons,List.sum_cons]
   rw[ih,←list_sum_add]
theorem act_mul {X:Type}(cols:List X)(M N:X→X→K)(v:X→K):act cols (matMul cols M N) v=act cols M (act cols N v):=by
 funext i
 unfold act matMul rowMap
 have he:cols.map (fun j=>(cols.map (fun k=>M i k*N k j)).sum*v j)=
     cols.map (fun j=>(cols.map (fun k=>M i k*N k j*v j)).sum):=by
   apply List.map_congr_left
   intro j _
   have he:cols.map (fun k=>M i k*N k j*v j)=cols.map (fun k=>v j*(M i k*N k j)):=by apply List.map_congr_left;intro k _;grind
   rw[he,list_sum_scale]
   grind
 rw[he,sum_swap]
 apply congrArg List.sum
 apply List.map_congr_left
 intro k _
 have he:cols.map (fun j=>M i k*N k j*v j)=cols.map (fun j=>M i k*(N k j*v j)):=by apply List.map_congr_left;intro j _;grind
 rw[he,list_sum_scale]
theorem act_basis {X:Type}[DecidableEq X](cols:List X)(M:X→X→K)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)(j:X):
 act cols M (basis j)=(fun i=>M i j):=by
 funext i
 unfold act basis
 have he:cols.map (fun k=>M i k*(if j=k then 1 else 0))=cols.map (fun k=>if k=j then M i k else 0):=by
   apply List.map_congr_left
   intro k _
   by_cases h:k=j
   · subst k;simp;grind
   · simp[h,Ne.symm h];grind
 rw[he,list_sum_single cols j _ hc (hAll j)]
theorem act_ext {X:Type}[DecidableEq X](cols:List X)(M N:X→X→K)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)
 (h:∀v:X→K,act cols M v=act cols N v):M=N:=by
 funext i j
 have H:=h (basis j)
 rw[act_basis cols M hc hAll,act_basis cols N hc hAll] at H
 exact congrFun H i
def identity {X:Type}[DecidableEq X]:X→X→K:=basis
theorem identity_act {X:Type}[DecidableEq X](cols:List X)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)(v:X→K):
 act cols (identity (K:=K)) v=v:=by
 funext i
 unfold act identity basis
 have he:cols.map (fun j=>(if i=j then (1:K) else 0)*v j)=cols.map (fun j=>if j=i then v j else 0):=by
   apply List.map_congr_left
   intro j _
   by_cases h:j=i
   · subst j;simp;grind
   · simp[h,Ne.symm h];grind
 rw[he,list_sum_single cols i _ hc (hAll i)]
theorem linear_sum {X:Type}[DecidableEq X](P:(X→K)→(X→K))
 (hAdd:∀r s,P (fun i=>r i+s i)=(fun i=>P r i+P s i))
 (hScale:∀a r,P (fun i=>a*r i)=(fun i=>a*P r i))
 (xs:List X)(v:X→K):
 P (rowSum xs v)=(fun i=>(xs.map (fun j=>v j*P (basis j) i)).sum):=by
 induction xs with
 |nil=>
   have he:rowSum [] v=(fun i=>0*v i):=by funext i;unfold rowSum;simp;grind
   rw[he,hScale]
   funext i
   simp
   grind
 |cons j xs ih=>
   have he:rowSum (j::xs) v=(fun i=>v j*basis j i+rowSum xs v i):=rfl
   rw[he,hAdd,hScale,ih]
   rfl
def linMat {X:Type}[DecidableEq X](P:(X→K)→(X→K))(i j:X):K:=P (basis j) i
theorem linMat_act {X:Type}[DecidableEq X](cols:List X)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)(P:(X→K)→(X→K))
 (hAdd:∀r s,P (fun i=>r i+s i)=(fun i=>P r i+P s i))
 (hScale:∀a r,P (fun i=>a*r i)=(fun i=>a*P r i))(v:X→K):
 act cols (linMat P) v=P v:=by
 have h:=linear_sum P hAdd hScale cols v
 rw[rowSum_full cols v hc hAll] at h
 rw[h]
 funext i
 unfold act linMat
 apply congrArg List.sum
 apply List.map_congr_left
 intro j _
 grind
def shift {X:Type}[DecidableEq X](M:X→X→K)(lam:K)(i j:X):K:=lam*identity i j-M i j
theorem shift_act {X:Type}[DecidableEq X](cols:List X)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)(M:X→X→K)(lam:K)(v:X→K):
 act cols (shift M lam) v=(fun i=>lam*v i-act cols M v i):=by
 funext i
 unfold act shift
 have he:cols.map (fun j=>(lam*identity i j-M i j)*v j)=
   cols.map (fun j=>lam*(identity i j*v j)+(-1:K)*(M i j*v j)):=by
   apply List.map_congr_left
   intro j _
   grind
 rw[he,list_sum_add,list_sum_scale,list_sum_scale]
 have h:=congrFun (identity_act cols hc hAll v) i
 unfold act at h
 rw[h]
 grind
theorem det_similarity_shift {X:Type}[DecidableEq X](rank:X→Nat)(cols:List X)(hc:cols.Nodup)
 (hs:cols.Pairwise (fun a b=>rank a<rank b))(hAll:∀i:X,i∈cols)(hchar:(1:K)≠ -1)
 (M T:X→X→K)(P Q:(X→K)→(X→K))
 (hPA:∀r s,P (fun i=>r i+s i)=(fun i=>P r i+P s i))
 (hPS:∀a r,P (fun i=>a*r i)=(fun i=>a*P r i))
 (hQA:∀r s,Q (fun i=>r i+s i)=(fun i=>Q r i+Q s i))
 (hQS:∀a r,Q (fun i=>a*r i)=(fun i=>a*Q r i))
 (hInv:∀v,P (Q v)=v)(hConj:∀v,act cols M (P v)=P (act cols T v))(lam:K):
 det rank cols (shift M lam)=det rank cols (shift T lam):=by
 let PM:=linMat P
 let QM:=linMat Q
 have hp:∀v,act cols PM v=P v:=linMat_act cols hc hAll P hPA hPS
 have hq:∀v,act cols QM v=Q v:=linMat_act cols hc hAll Q hQA hQS
 have hI:matMul cols PM QM=identity:=by
   apply act_ext cols _ _ hc hAll
   intro v
   rw[act_mul,hq,hp,hInv,identity_act cols hc hAll]
 have hdet:=determinant_mul rank cols hc hs hAll hchar PM QM
 rw[hI] at hdet
 have hid:det (K:=K) rank cols identity=1:=detRows_basis rank cols hc hs
 rw[hid] at hdet
 have hPN:det rank cols PM≠0:=by intro he;rw[he] at hdet;grind
 have he:matMul cols (shift M lam) PM=matMul cols PM (shift T lam):=by
   apply act_ext cols _ _ hc hAll
   intro v
   rw[act_mul,act_mul,hp,hp,shift_act cols hc hAll,shift_act cols hc hAll,hConj]
   have he:(fun i=>lam*v i-act cols T v i)=(fun i=>lam*v i+(-1:K)*act cols T v i):=by funext i;grind
   rw[he,hPA,hPS,hPS]
   funext i
   grind
 have h1:=determinant_mul rank cols hc hs hAll hchar (shift M lam) PM
 have h2:=determinant_mul rank cols hc hs hAll hchar PM (shift T lam)
 rw[he,h2] at h1
 grind
end VuDetSimilarity
#print axioms VuDetSimilarity.linMat_act
#print axioms VuDetSimilarity.det_similarity_shift

