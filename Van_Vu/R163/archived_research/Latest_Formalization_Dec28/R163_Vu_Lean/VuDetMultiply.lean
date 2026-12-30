import VuDetNormalize
namespace VuDetMultiply
open VuDetWords VuDetRows VuDetAlt VuDetUnique VuDetNormalize Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K]
def rowMap {X:Type}(cols:List X)(N:X→X→K)(r:X→K):X→K:=
 fun j=>(cols.map (fun i=>r i*N i j)).sum
def matMul {X:Type}(cols:List X)(M N:X→X→K):X→X→K:=fun i=>rowMap cols N (M i)
def det {X:Type}(rank:X→Nat)(cols:List X)(M:X→X→K):K:=detRows rank cols (cols.map M)
theorem rowMap_add {X:Type}(cols:List X)(N:X→X→K)(r s:X→K):
 rowMap cols N (fun i=>r i+s i)=(fun j=>rowMap cols N r j+rowMap cols N s j):=by
 funext j
 unfold rowMap
 have he:cols.map (fun i=>(r i+s i)*N i j)=cols.map (fun i=>r i*N i j+s i*N i j):=by
   apply List.map_congr_left
   intro i _
   grind
 rw[he,list_sum_add]
theorem rowMap_scale {X:Type}(cols:List X)(N:X→X→K)(a:K)(r:X→K):
 rowMap cols N (fun i=>a*r i)=(fun j=>a*rowMap cols N r j):=by
 funext j
 unfold rowMap
 have he:cols.map (fun i=>a*r i*N i j)=cols.map (fun i=>a*(r i*N i j)):=by
   apply List.map_congr_left
   intro i _
   grind
 rw[he,list_sum_scale]
theorem rowMap_basis {X:Type}[DecidableEq X](cols:List X)(N:X→X→K)(hc:cols.Nodup)(hAll:∀i:X,i∈cols)(i:X):
 rowMap cols N (basis i)=N i:=by
 funext j
 unfold rowMap
 have he:cols.map (fun k=>basis i k*N k j)=cols.map (fun k=>if k=i then N k j else 0):=by
   apply List.map_congr_left
   intro k _
   unfold basis
   by_cases h:k=i
   · subst k;simp;grind
   · simp[h,Ne.symm h];grind
 rw[he,list_sum_single cols i _ hc (hAll i)]
theorem map_swap {X Y:Type}(f:X→Y)(rs:List X)(k:Nat):(swapAdj k rs).map f=swapAdj k (rs.map f):=by
 induction k generalizing rs with
 |zero=>cases rs with |nil=>rfl |cons r rs=>cases rs <;> rfl
 |succ k ih=>cases rs with |nil=>rfl |cons r rs=>simp only[swapAdj,List.map_cons,ih]
theorem form_transform {X:Type}(F:List (X→K)→K)(hF:AltLinear X K F)(T:(X→K)→(X→K))
 (hAdd:∀r s,T (fun i=>r i+s i)=(fun i=>T r i+T s i))
 (hScale:∀a r,T (fun i=>a*r i)=(fun i=>a*T r i)):
 AltLinear X K (fun rs=>F (rs.map T)):=by
 constructor
 · intro pre post r s
   simp only[List.map_append,List.map_cons,hAdd]
   exact hF.add_row _ _ _ _
 · intro pre post a r
   simp only[List.map_append,List.map_cons,hScale]
   exact hF.scale_row _ _ _ _
 · intro rs k hk
   rw[map_swap]
   exact hF.swap_row _ _ (by rw[List.length_map];exact hk)
 · intro rs hn
   exact hF.repeat_row _ (fun he=>hn (nodup_of_map T rs he))
theorem form_scale {X:Type}(F:List (X→K)→K)(hF:AltLinear X K F)(a:K):AltLinear X K (fun rs=>a*F rs):=by
 constructor
 · intro pre post r s
   have h:=hF.add_row pre post r s
   grind
 · intro pre post c r
   have h:=hF.scale_row pre post c r
   grind
 · intro rs k hk
   have h:=hF.swap_row rs k hk
   grind
 · intro rs hn
   have h:=hF.repeat_row rs hn
   grind
theorem determinant_mul {X:Type}[DecidableEq X](rank:X→Nat)(cols:List X)(hc:cols.Nodup)
 (hs:cols.Pairwise (fun a b=>rank a<rank b))(hAll:∀i:X,i∈cols)(hchar:(1:K)≠ -1)(M N:X→X→K):
 det rank cols (matMul cols M N)=det rank cols M*det rank cols N:=by
 let D:=detRows (K:=K) rank cols
 let T:=rowMap cols N
 let F:=fun rs:List (X→K)=>D (rs.map T)
 let G:=fun rs:List (X→K)=>det rank cols N*D rs
 have hD:AltLinear X K D:=det_alt_linear rank cols hc hchar
 have hF:AltLinear X K F:=form_transform D hD T (rowMap_add cols N) (rowMap_scale cols N)
 have hG:AltLinear X K G:=form_scale D hD (det rank cols N)
 have hbase:F (cols.map basis)=G (cols.map basis):=by
   unfold F G
   have he:(cols.map basis).map T=cols.map N:=by
     rw[List.map_map]
     apply List.map_congr_left
     intro i _
     exact rowMap_basis cols N hc hAll i
   rw[he]
   have h1:D (cols.map basis)=1:=detRows_basis rank cols hc hs
   rw[h1]
   unfold det
   change D (cols.map N)=D (cols.map N)*1
   grind
 have H:=agreement_full F G hF hG cols hc hAll hbase (cols.map M) (List.length_map ..)
 unfold F G at H
 rw[List.map_map] at H
 change D (cols.map (fun i=>T (M i)))=D (cols.map M)*D (cols.map N)
 change D (cols.map (fun i=>T (M i)))=D (cols.map N)*D (cols.map M) at H
 grind
end VuDetMultiply
#print axioms VuDetMultiply.determinant_mul

