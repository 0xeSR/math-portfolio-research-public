import R04PauliOperator
namespace R118Elimination
open Lean.Grind R04PauliOperator
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
def pre (a:Nat→F):Nat→F
 | 0=>0
 | i+1=>pre a i+a i
theorem prefix_succ (a:Nat→F)(i:Nat):pre a (i+1)=pre a i+a i:=rfl
theorem prefix_range (a:Nat→F)(m:Nat):pre a m=sumOn (List.range m) a:=by
 induction m with
 | zero=>rfl
 | succ i ih=>
   rw[prefix_succ,ih,List.range_succ]
   have h:∀l:List Nat,sumOn (l++[i]) a=sumOn l a+a i:=by
     intro l;induction l with
     | nil=>simp[sumOn];grind
     | cons x xs ih=>rw[List.cons_append,sumOn,sumOn,ih];grind
   rw[h]
theorem prefix_linear (a b:Nat→F)(m:Nat):pre (fun i=>a i+b i) m=pre a m+pre b m:=by
 rw[prefix_range,prefix_range,prefix_range,sumOn_add]
theorem prefix_scale (a:Nat→F)(c:F)(m:Nat):pre (fun i=>c*a i) m=c*pre a m:=by
 rw[prefix_range,prefix_range,sumOn_mul_left]
theorem prefix_sub (a b:Nat→F)(m:Nat):pre (fun i=>a i-b i) m=pre a m-pre b m:=by
 induction m with
 | zero=>change (0:F)=0-0;grind
 | succ i ih=>rw[prefix_succ,prefix_succ,prefix_succ,ih];grind
theorem prefix_diff (x:Nat→F)(m:Nat):pre (fun i=>x (i+1)-x i) m=x m-x 0:=by
 induction m with
 | zero=>change (0:F)=x 0-x 0;grind
 | succ i ih=>rw[prefix_succ,ih];grind
theorem sum_split_lt (a:Nat→F)(i m:Nat):
 sumOn (List.range m) (fun j=>if j<i then a j else 0)=pre a (min i m):=by
 induction m with
 | zero=>simp[pre,sumOn]
 | succ m ih=>
   rw[List.range_succ]
   have happ:∀l:List Nat,sumOn (l++[m]) (fun j=>if j<i then a j else 0)=
       sumOn l (fun j=>if j<i then a j else 0)+(if m<i then a m else 0):=by
      intro l;induction l with
      | nil=>simp[sumOn];grind
      | cons x xs ih=>rw[List.cons_append,sumOn,sumOn,ih];grind
   rw[happ,ih]
   by_cases h:m<i
   · have hmin:min i m=m:=by omega
     have hmin':min i (m+1)=m+1:=by omega
     rw[if_pos h,hmin,hmin',prefix_succ]
   · have hmin:min i m=i:=by omega
     have hmin':min i (m+1)=i:=by omega
     rw[if_neg h,hmin,hmin'];grind
theorem sum_split_ge (a:Nat→F)(i m:Nat):
 sumOn (List.range m) (fun j=>if i≤j then a j else 0)=pre a m-pre a (min i m):=by
 have he:sumOn (List.range m) a=
   sumOn (List.range m) (fun j=>if j<i then a j else 0)+
   sumOn (List.range m) (fun j=>if i≤j then a j else 0):=by
   rw[←sumOn_add];apply sumOn_congr;intro j _
   by_cases h:j<i
   · rw[if_pos h,if_neg (by omega)];grind
   · rw[if_neg h,if_pos (by omega)];grind
 rw[sum_split_lt,←prefix_range] at he
 grind
def table (r c:Nat→F)(t:F)(i j:Nat):F:=r i*c j*(if j<i then t else 1)
def rowSum (r c:Nat→F)(t:F)(m i:Nat):F:=sumOn (List.range m) (fun j=>table r c t i j)
def colSum (r c:Nat→F)(t:F)(m j:Nat):F:=sumOn (List.range m) (fun i=>table r c t i j)
def triangular (r c:Nat→F)(t:F)(m:Nat):F:=sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>if j<i then table r c t i j else 0))
theorem row_formula (r c:Nat→F)(t:F)(m i:Nat)(hi:i≤m):
 rowSum r c t m i=r i*(pre c m+(t-1)*pre c i):=by
 unfold rowSum table
 have he:(fun j=>r i*c j*(if j<i then t else 1))=(fun j=>r i*(c j+(t-1)*(if j<i then c j else 0))):=by
   funext j;split <;> grind
 rw[he,sumOn_mul_left,sumOn_add,sumOn_mul_left,←prefix_range,sum_split_lt]
 have hm:min i m=i:=by omega
 rw[hm]
theorem column_formula (r c:Nat→F)(t:F)(m j:Nat)(hj:j<m):
 colSum r c t m j=c j*(t*pre r m-(t-1)*pre r (j+1)):=by
 unfold colSum table
 have he:(fun i=>r i*c j*(if j<i then t else 1))=(fun i=>c j*(t*r i-(t-1)*(if i<j+1 then r i else 0))):=by
   funext i;by_cases h:j<i
   · rw[if_pos h,if_neg (by omega)];grind
   · rw[if_neg h,if_pos (by omega)];grind
 rw[he,sumOn_mul_left]
 have hf:(fun i=>t*r i-(t-1)*(if i<j+1 then r i else 0))=(fun i=>t*r i+(-(t-1))*(if i<j+1 then r i else 0)):=by funext i;grind
 rw[hf,sumOn_add,sumOn_mul_left,sumOn_mul_left,←prefix_range,sum_split_lt]
 have hm:min (j+1) m=j+1:=by omega
 rw[hm];grind
theorem triangular_formula (r c:Nat→F)(t:F)(m:Nat):
 triangular r c t m=t*sumOn (List.range m) (fun i=>r i*pre c i):=by
 unfold triangular
 have he:sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>if j<i then table r c t i j else 0))=
    sumOn (List.range m) (fun i=>t*(r i*pre c i)):=by
   apply sumOn_congr;intro i hi
   have him:i<m:=List.mem_range.mp hi
   have hh:(fun j=>if j<i then table r c t i j else 0)=(fun j=>(t*r i)*(if j<i then c j else 0)):=by
     funext j;by_cases h:j<i
     · rw[if_pos h,if_pos h];unfold table;rw[if_pos h];grind
     · rw[if_neg h,if_neg h];grind
   rw[hh,sumOn_mul_left,sum_split_lt]
   have hmin:min i m=i:=by omega
   rw[hmin];grind
 rw[he,sumOn_mul_left]
theorem total_formula (r c:Nat→F)(t:F)(m:Nat):
 sumOn (List.range m) (rowSum r c t m)=pre r m*pre c m+(t-1)*sumOn (List.range m) (fun i=>r i*pre c i):=by
 have he:sumOn (List.range m) (rowSum r c t m)=sumOn (List.range m) (fun i=>r i*pre c m+(t-1)*(r i*pre c i)):=by
   apply sumOn_congr;intro i hi
   rw[row_formula r c t m i (Nat.le_of_lt (List.mem_range.mp hi))]
   grind
 rw[he,sumOn_add,sumOn_mul_right,sumOn_mul_left,←prefix_range]
theorem prefix_margin_crossing (r c:Nat→F)(t:F)(m i:Nat)(hi:i≤m):
 pre (rowSum r c t m) i-pre (colSum r c t m) i =
 pre r i*(pre c m-pre c i)-t*(pre r m-pre r i)*pre c i:=by
 induction i with
 | zero=>change (0:F)-0=0*(pre c m-0)-t*(pre r m-0)*0;grind
 | succ i ih=>
   have hlt:i<m:=by omega
   rw[prefix_succ,prefix_succ, row_formula r c t m i (by omega),column_formula r c t m i hlt]
   have hh:=ih (by omega)
   rw[prefix_succ r i,prefix_succ c i] at *
   grind
def Xval (c:Nat→F)(t:F)(i:Nat):F:=1+(t-1)*pre c i
def delta (R C:Nat→F)(i:Nat):F:=pre R i-pre C i
def kval (r:Nat→F)(t:F)(m:Nat):F:=t*pre r m/(t-1)
theorem delta_succ (R C:Nat→F)(i:Nat):delta R C (i+1)=delta R C i+R i-C i:=by unfold delta;rw[prefix_succ,prefix_succ];grind
theorem forward_delta_identity (r c:Nat→F)(t:F)(m i:Nat)(h:i≤m)(hc:pre c m=1)(ht:t≠1):
 delta (rowSum r c t m) (colSum r c t m) i =
 pre r i*Xval c t i-kval r t m*(Xval c t i-1):=by
 unfold delta Xval kval
 rw[prefix_margin_crossing r c t m i h,hc]
 have hn:t-1≠0:=by grind
 grind
theorem forward_A_identity (r c:Nat→F)(t:F)(m i:Nat)(h:i≤m)(hc:pre c m=1)(ht:t≠1)(hx:Xval c t i≠0):
 pre r i=kval r t m+(delta (rowSum r c t m) (colSum r c t m) i-kval r t m)/Xval c t i:=by
 have hh:=forward_delta_identity r c t m i h hc ht
 grind
theorem forward_row_price (r c:Nat→F)(t:F)(m i:Nat)(h:i≤m)(hc:pre c m=1)(hx:Xval c t i≠0):
 r i=rowSum r c t m i/Xval c t i:=by
 have hr:=row_formula r c t m i h
 rw[hc] at hr
 change rowSum r c t m i=r i*Xval c t i at hr
 grind
theorem forward_ratio_cross (r c:Nat→F)(t:F)(m i:Nat)(hi:i<m)(hc:pre c m=1)(ht:t≠1)
 (hx:Xval c t i≠0)(hy:Xval c t (i+1)≠0):
 (kval r t m-delta (rowSum r c t m) (colSum r c t m) (i+1))*Xval c t i=
 (kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i)*Xval c t (i+1):=by
 have hA:=forward_A_identity r c t m i (by omega) hc ht hx
 have hB:=forward_A_identity r c t m (i+1) (by omega) hc ht hy
 have hR:=forward_row_price r c t m i (by omega) hc hx
 rw[prefix_succ,hA,hR] at hB
 grind
theorem forward_ratio (r c:Nat→F)(t:F)(m i:Nat)(hi:i<m)(hc:pre c m=1)(ht:t≠1)
 (hx:Xval c t i≠0)(hy:Xval c t (i+1)≠0)
 (hd:kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i≠0):
 Xval c t (i+1)/Xval c t i=
 (kval r t m-delta (rowSum r c t m) (colSum r c t m) (i+1))/
 (kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i):=by
 have he:=forward_ratio_cross r c t m i hi hc ht hx hy
 grind
def productPrefix (a:Nat→F):Nat→F
 | 0=>1
 | i+1=>productPrefix a i*a i
def Pval (R C:Nat→F)(m:Nat)(k:F):F:=productPrefix (fun i=>k-delta R C (i+1)) m
def Qval (R C:Nat→F)(m:Nat)(k:F):F:=productPrefix (fun i=>k-delta R C i-R i) m
theorem product_prefix_nonzero (a:Nat→F)(m:Nat)(h:∀i,i<m→a i≠0):productPrefix a m≠0:=by
 induction m with
 | zero=>change (1:F)≠0;grind
 | succ m ih=>
   change productPrefix a m*a m≠0
   have h1:=ih (fun i hi=>h i (by omega))
   have h2:=h m (by omega)
   intro hz
   have hh:=congrArg (fun x=>x*(a m)⁻¹) hz
   grind
theorem ratio_product (X a b:Nat→F)(m:Nat)(hX:X 0=1)(hb:∀i,i<m→b i≠0)
 (hrec:∀i,i<m→X (i+1)=X i*a i/b i):
 X m=productPrefix a m/productPrefix b m:=by
 induction m with
 | zero=>rw[hX];change (1:F)=1/1;grind
 | succ m ih=>
   rw[hrec m (by omega),ih (fun i hi=>hb i (by omega)) (fun i hi=>hrec i (by omega))]
   change (productPrefix a m/productPrefix b m)*a m/b m=(productPrefix a m*a m)/(productPrefix b m*b m)
   have h1:=product_prefix_nonzero b m (fun i hi=>hb i (by omega))
   have h2:=hb m (by omega)
   have hh:=product_prefix_nonzero b (m+1) hb
   change productPrefix b m*b m≠0 at hh
   grind
theorem X_zero (c:Nat→F)(t:F):Xval c t 0=1:=by unfold Xval pre;grind
theorem X_end (c:Nat→F)(t:F)(m:Nat)(hc:pre c m=1):Xval c t m=t:=by unfold Xval;rw[hc];grind
theorem forward_product_ratio (r c:Nat→F)(t:F)(m:Nat)(hc:pre c m=1)(ht:t≠1)
 (hx:∀i,i≤m→Xval c t i≠0)
 (hd:∀i,i<m→kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i≠0):
 t=Pval (rowSum r c t m) (colSum r c t m) m (kval r t m)/Qval (rowSum r c t m) (colSum r c t m) m (kval r t m):=by
 calc
  t=Xval c t m:=(X_end c t m hc).symm
  _= _ :=by
    unfold Pval Qval
    apply ratio_product _ _ _ _ (X_zero c t) hd
    intro i hi
    have hr:=forward_ratio r c t m i hi hc ht (hx i (by omega)) (hx (i+1) (by omega)) (hd i hi)
    have hn:=hx i (by omega)
    grind
theorem forward_T_formula (r c:Nat→F)(t:F)(m:Nat)(hc:pre c m=1)(ht:t≠1)
 (hN:sumOn (List.range m) (rowSum r c t m)=1):
 triangular r c t m=t/(t-1)-kval r t m:=by
 have he:=total_formula r c t m
 rw[hN,hc] at he
 rw[triangular_formula]
 unfold kval
 have hn:t-1≠0:=by grind
 grind
theorem forward_elimination (r c:Nat→F)(t:F)(m:Nat)(hc:pre c m=1)(ht:t≠1)
 (hN:sumOn (List.range m) (rowSum r c t m)=1)
 (hx:∀i,i≤m→Xval c t i≠0)
 (hd:∀i,i<m→kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i≠0):
 let k:=kval r t m
 let P:=Pval (rowSum r c t m) (colSum r c t m) m k
 let Q:=Qval (rowSum r c t m) (colSum r c t m) m k
 Q≠0∧P-Q≠0∧t=P/Q∧triangular r c t m=P/(P-Q)-k:=by
 dsimp only
 let R:=rowSum r c t m
 let C:=colSum r c t m
 let k:=kval r t m
 let P:=Pval R C m k
 let Q:=Qval R C m k
 have hQ:Q≠0:=product_prefix_nonzero _ m hd
 have hratio:t=P/Q:=forward_product_ratio r c t m hc ht hx hd
 have hn:P-Q≠0:=by
   intro h
   have he:P=Q:=by grind
   rw[he] at hratio
   exact ht (by grind)
 refine ⟨hQ,hn,hratio,?_⟩
 have he:=forward_T_formula r c t m hc ht hN
 change triangular r c t m=t/(t-1)-k at he
 have ht1:t-1≠0:=by grind
 rw[he]
 change t/(t-1)-k=P/(P-Q)-k
 grind
def inverseX (R C:Nat→F)(k:F):Nat→F
 | 0=>1
 | i+1=>inverseX R C k i*(k-delta R C (i+1))/(k-delta R C i-R i)
def inverseT (R C:Nat→F)(m:Nat)(k:F):F:=Pval R C m k/Qval R C m k
def inverseR (R C:Nat→F)(k:F)(i:Nat):F:=R i/inverseX R C k i
def inverseC (R C:Nat→F)(m:Nat)(k:F)(i:Nat):F:=(inverseX R C k (i+1)-inverseX R C k i)/(inverseT R C m k-1)
theorem inverseX_product (R C:Nat→F)(k:F)(m:Nat)(hQ:∀i,i<m→k-delta R C i-R i≠0):
 inverseX R C k m=inverseT R C m k:=by
 unfold inverseT Pval Qval
 exact ratio_product _ _ _ _ rfl hQ (fun i _=>rfl)
theorem inverseX_nonzero (R C:Nat→F)(k:F)(m:Nat)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0):
 inverseX R C k m≠0:=by
 induction m with
 | zero=>change (1:F)≠0;grind
 | succ m ih=>
   change inverseX R C k m*(k-delta R C (m+1))/(k-delta R C m-R m)≠0
   have h1:=ih (fun i hi=>hP i (by omega)) (fun i hi=>hQ i (by omega))
   have h2:=hP m (by omega)
   have h3:=hQ m (by omega)
   intro hz
   have hh:=congrArg (fun x=>x*(k-delta R C m-R m)*(k-delta R C (m+1))⁻¹) hz
   grind
theorem inverse_T_nonzero (R C:Nat→F)(m:Nat)(k:F)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0):
 inverseT R C m k≠0:=by rw[←inverseX_product R C k m hQ];exact inverseX_nonzero R C k m hP hQ
theorem inverse_T_not_one (R C:Nat→F)(m:Nat)(k:F)
 (hQ:∀i,i<m→k-delta R C i-R i≠0)(hneq:Pval R C m k-Qval R C m k≠0):
 inverseT R C m k≠1:=by
 unfold inverseT
 have hn:Qval R C m k≠0:=product_prefix_nonzero _ _ hQ
 intro h
 have hh:=congrArg (fun x=>x*Qval R C m k) h
 grind
theorem inverse_A_telescopes (R C:Nat→F)(k:F)(m:Nat)(hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0):
 pre (inverseR R C k) m=k+(delta R C m-k)/inverseX R C k m:=by
 induction m with
 | zero=>change (0:F)=k+((0-0)-k)/1;grind
 | succ m ih=>
   rw[prefix_succ,ih (fun i hi=>hP i (by omega)) (fun i hi=>hQ i (by omega))]
   unfold inverseR
   have h1:=inverseX_nonzero R C k m (fun i hi=>hP i (by omega)) (fun i hi=>hQ i (by omega))
   have h2:=inverseX_nonzero R C k (m+1) hP hQ
   have hd:=hQ m (by omega)
   have hp:=hP m (by omega)
   have he:inverseX R C k (m+1)=inverseX R C k m*(k-delta R C (m+1))/(k-delta R C m-R m):=rfl
   grind
theorem inverse_B_telescopes (R C:Nat→F)(k:F)(m i:Nat):
 pre (inverseC R C m k) i=(inverseX R C k i-1)/(inverseT R C m k-1):=by
 induction i with
 | zero=>change (0:F)=(1-1)/(inverseT R C m k-1);grind
 | succ i ih=>rw[prefix_succ,ih];unfold inverseC;grind
theorem inverse_c_total (R C:Nat→F)(m:Nat)(k:F)
 (hQ:∀i,i<m→k-delta R C i-R i≠0)(hneq:Pval R C m k-Qval R C m k≠0):
 pre (inverseC R C m k) m=1:=by
 rw[inverse_B_telescopes,inverseX_product R C k m hQ]
 have h:=inverse_T_not_one R C m k hQ hneq
 grind
theorem inverse_r_total (R C:Nat→F)(m:Nat)(k:F)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)(hR:pre R m=1)(hC:pre C m=1):
 pre (inverseR R C k) m=k*(1-1/inverseT R C m k):=by
 rw[inverse_A_telescopes R C k m hP hQ,inverseX_product R C k m hQ]
 unfold delta
 rw[hR,hC]
 grind
theorem inverse_row (R C:Nat→F)(m i:Nat)(k:F)(hi:i<m)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)
 (hneq:Pval R C m k-Qval R C m k≠0):
 rowSum (inverseR R C k) (inverseC R C m k) (inverseT R C m k) m i=R i:=by
 rw[row_formula _ _ _ _ _ (by omega),inverse_c_total R C m k hQ hneq,inverse_B_telescopes]
 unfold inverseR
 have hx:=inverseX_nonzero R C k i (fun j hj=>hP j (by omega)) (fun j hj=>hQ j (by omega))
 have ht:=inverse_T_not_one R C m k hQ hneq
 grind
theorem inverse_col (R C:Nat→F)(m j:Nat)(k:F)(hj:j<m)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)
 (hneq:Pval R C m k-Qval R C m k≠0)(hR:pre R m=1)(hC:pre C m=1):
 colSum (inverseR R C k) (inverseC R C m k) (inverseT R C m k) m j=C j:=by
 rw[column_formula _ _ _ _ _ hj,inverse_r_total R C m k hP hQ hR hC,
  inverse_A_telescopes R C k (j+1) (fun i hi=>hP i (by omega)) (fun i hi=>hQ i (by omega))]
 unfold inverseC
 let t:=inverseT R C m k
 let X:=inverseX R C k j
 let Y:=inverseX R C k (j+1)
 let d:=delta R C j
 let e:=delta R C (j+1)
 change (Y-X)/(t-1)*(t*(k*(1-1/t))-(t-1)*(k+(e-k)/Y))=C j
 have ht:=inverse_T_nonzero R C m k hP hQ
 have ht1:=inverse_T_not_one R C m k hQ hneq
 have hY:=inverseX_nonzero R C k (j+1) (fun i hi=>hP i (by omega)) (fun i hi=>hQ i (by omega))
 have hX:=inverseX_nonzero R C k j (fun i hi=>hP i (by omega)) (fun i hi=>hQ i (by omega))
 have hd:=hQ j hj
 have hp:=hP j hj
 have hrec:Y=X*(k-e)/(k-d-R j):=rfl
 have hdelta:e=d+R j-C j:=delta_succ R C j
 grind
theorem inverse_total (R C:Nat→F)(m:Nat)(k:F)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)
 (hneq:Pval R C m k-Qval R C m k≠0)(hR:pre R m=1):
 sumOn (List.range m) (rowSum (inverseR R C k) (inverseC R C m k) (inverseT R C m k) m)=1:=by
 have he:sumOn (List.range m) (rowSum (inverseR R C k) (inverseC R C m k) (inverseT R C m k) m)=sumOn (List.range m) R:=by
   apply sumOn_congr;intro i hi;exact inverse_row R C m i k (List.mem_range.mp hi) hP hQ hneq
 rw[he,←prefix_range,hR]
theorem inverse_T_target (R C:Nat→F)(m:Nat)(k:F)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)
 (hneq:Pval R C m k-Qval R C m k≠0)(hR:pre R m=1)(hC:pre C m=1):
 triangular (inverseR R C k) (inverseC R C m k) (inverseT R C m k) m=
 Pval R C m k/(Pval R C m k-Qval R C m k)-k:=by
 have hc:=inverse_c_total R C m k hQ hneq
 have ht:=inverse_T_not_one R C m k hQ hneq
 have htotal:=inverse_total R C m k hP hQ hneq hR
 rw[forward_T_formula _ _ _ _ hc ht htotal]
 unfold kval
 rw[inverse_r_total R C m k hP hQ hR hC]
 let t:=inverseT R C m k
 let P:=Pval R C m k
 let Q:=Qval R C m k
 have hQ0:Q≠0:=product_prefix_nonzero _ _ hQ
 have ht0:t≠0:=inverse_T_nonzero R C m k hP hQ
 have htt:t=P/Q:=rfl
 change t/(t-1)-t*(k*(1-1/t))/(t-1)=P/(P-Q)-k
 grind
theorem inverse_nonzero_weights (R C:Nat→F)(m i:Nat)(k:F)(hi:i<m)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)
 (hneq:Pval R C m k-Qval R C m k≠0)(hr:R i≠0)(hc:C i≠0):
 inverseR R C k i≠0∧inverseC R C m k i≠0:=by
 have hx:=inverseX_nonzero R C k i (fun j hj=>hP j (by omega)) (fun j hj=>hQ j (by omega))
 have hy:=inverseX_nonzero R C k (i+1) (fun j hj=>hP j (by omega)) (fun j hj=>hQ j (by omega))
 have ht:=inverse_T_not_one R C m k hQ hneq
 have hdelta:=delta_succ R C i
 have hrec:inverseX R C k (i+1)=inverseX R C k i*(k-delta R C (i+1))/(k-delta R C i-R i):=rfl
 have hd:=hQ i hi
 constructor
 · unfold inverseR;grind
 · unfold inverseC;grind
theorem forward_recover_X (r c:Nat→F)(t:F)(m i:Nat)(hmi:i≤m)(hc:pre c m=1)(ht:t≠1)
 (hx:∀j,j≤m→Xval c t j≠0)
 (hd:∀j,j<m→kval r t m-delta (rowSum r c t m) (colSum r c t m) j-rowSum r c t m j≠0):
 inverseX (rowSum r c t m) (colSum r c t m) (kval r t m) i=Xval c t i:=by
 induction i with
 | zero=>change (1:F)=Xval c t 0;rw[X_zero]
 | succ i ih=>
   have hi:i<m:=by omega
   change inverseX (rowSum r c t m) (colSum r c t m) (kval r t m) i*
     (kval r t m-delta (rowSum r c t m) (colSum r c t m) (i+1))/
     (kval r t m-delta (rowSum r c t m) (colSum r c t m) i-rowSum r c t m i)=Xval c t (i+1)
   rw[ih (by omega)]
   have he:=forward_ratio r c t m i hi hc ht (hx i (by omega)) (hx (i+1) (by omega)) (hd i hi)
   have hxn:=hx i (by omega)
   grind
theorem forward_recover_weights (r c:Nat→F)(t:F)(m i:Nat)(hi:i<m)(hc:pre c m=1)(ht:t≠1)
 (hx:∀j,j≤m→Xval c t j≠0)
 (hd:∀j,j<m→kval r t m-delta (rowSum r c t m) (colSum r c t m) j-rowSum r c t m j≠0):
 inverseR (rowSum r c t m) (colSum r c t m) (kval r t m) i=r i∧
 inverseC (rowSum r c t m) (colSum r c t m) m (kval r t m) i=c i:=by
 constructor
 · unfold inverseR
   rw[forward_recover_X r c t m i (by omega) hc ht hx hd,←forward_row_price r c t m i (by omega) hc (hx i (by omega))]
 · unfold inverseC inverseT
   rw[←forward_product_ratio r c t m hc ht hx hd,forward_recover_X r c t m i (by omega) hc ht hx hd,forward_recover_X r c t m (i+1) (by omega) hc ht hx hd]
   unfold Xval
   rw[prefix_succ]
   grind
theorem inverse_recover_k (R C:Nat→F)(m:Nat)(k:F)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)
 (hneq:Pval R C m k-Qval R C m k≠0)(hR:pre R m=1)(hC:pre C m=1):
 kval (inverseR R C k) (inverseT R C m k) m=k:=by
 unfold kval
 rw[inverse_r_total R C m k hP hQ hR hC]
 have ht:=inverse_T_nonzero R C m k hP hQ
 have ht1:=inverse_T_not_one R C m k hQ hneq
 grind
theorem rational_inverse_exact (R C:Nat→F)(m:Nat)(k:F)
 (hP:∀i,i<m→k-delta R C (i+1)≠0)(hQ:∀i,i<m→k-delta R C i-R i≠0)
 (hneq:Pval R C m k-Qval R C m k≠0)(hR:pre R m=1)(hC:pre C m=1):
 let t:=inverseT R C m k
 let r:=inverseR R C k
 let c:=inverseC R C m k
 t≠0∧t≠1∧pre c m=1∧
 (∀i,i<m→rowSum r c t m i=R i∧colSum r c t m i=C i)∧
 sumOn (List.range m) (rowSum r c t m)=1∧
 triangular r c t m=Pval R C m k/(Pval R C m k-Qval R C m k)-k∧
 kval r t m=k:=
 ⟨inverse_T_nonzero R C m k hP hQ,inverse_T_not_one R C m k hQ hneq,inverse_c_total R C m k hQ hneq,
 fun i hi=>⟨inverse_row R C m i k hi hP hQ hneq,inverse_col R C m i k hi hP hQ hneq hR hC⟩,
 inverse_total R C m k hP hQ hneq hR,inverse_T_target R C m k hP hQ hneq hR hC,
 inverse_recover_k R C m k hP hQ hneq hR hC⟩
#print axioms rational_inverse_exact
#print axioms forward_recover_weights
#print axioms inverse_T_target
#print axioms inverse_col
#print axioms inverse_nonzero_weights
#print axioms forward_elimination
#print axioms prefix_margin_crossing
#print axioms triangular_formula
end R118Elimination

