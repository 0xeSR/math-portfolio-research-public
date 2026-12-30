import R118Complete
namespace R118Gauge
open Lean.Grind R04PauliOperator R118Elimination R118Degree R118RimGraph R118Complete
variable {F:Type}[Field F]
local instance : NatCast F:=Semiring.natCast
def evenGauge (a b:Nat→F):Nat→F
 | 0=>1
 | i+1=>a i*evenGauge a b i/b i
def oddGauge (a b:Nat→F)(i:Nat):F:=1/(a i*evenGauge a b i)
def next (m i:Nat):Nat:=if i+1=m then 0 else i+1
def gaugeA (a b:Nat→F)(i:Nat):F:=a i*evenGauge a b i*oddGauge a b i
def gaugeB (a b:Nat→F)(m i:Nat):F:=b i*oddGauge a b i*evenGauge a b (next m i)
def gaugeR (a b r:Nat→F)(i:Nat):F:=r i*evenGauge a b i
def gaugeC (a b c:Nat→F)(i:Nat):F:=c i*oddGauge a b i
def gaugeT (a b:Nat→F)(m:Nat):F:=gaugeB a b m (m-1)
theorem evenGauge_nonzero (a b:Nat→F)(i:Nat)(ha:∀j,j<i→a j≠0)(hb:∀j,j<i→b j≠0):evenGauge a b i≠0:=by
 induction i with
 | zero=>change (1:F)≠0;grind
 | succ i ih=>
   change a i*evenGauge a b i/b i≠0
   have h1:=ih (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have h2:=ha i (by omega)
   have h3:=hb i (by omega)
   intro hz
   have hh:=congrArg (fun x=>x*b i*(a i)⁻¹) hz
   grind
theorem oddGauge_nonzero (a b:Nat→F)(i:Nat)(ha:∀j,j≤i→a j≠0)(hb:∀j,j<i→b j≠0):oddGauge a b i≠0:=by
 unfold oddGauge
 have h1:=evenGauge_nonzero a b i (fun j hj=>ha j (by omega)) hb
 have h2:=ha i (by omega)
 have h3:a i*evenGauge a b i≠0:=by intro h;have hh:=congrArg (fun x=>x*(a i)⁻¹) h;grind
 grind
theorem gaugeA_one (a b:Nat→F)(i:Nat)(ha:∀j,j≤i→a j≠0)(hb:∀j,j<i→b j≠0):gaugeA a b i=1:=by
 unfold gaugeA oddGauge
 have h1:=evenGauge_nonzero a b i (fun j hj=>ha j (by omega)) hb
 have h2:=ha i (by omega)
 have h3:a i*evenGauge a b i≠0:=by intro h;have hh:=congrArg (fun x=>x*(a i)⁻¹) h;grind
 grind
theorem gaugeB_one (a b:Nat→F)(m i:Nat)(hi:i+1<m)(ha:∀j,j≤i→a j≠0)(hb:∀j,j≤i→b j≠0):gaugeB a b m i=1:=by
 unfold gaugeB oddGauge next
 rw[if_neg (by omega),evenGauge]
 have h1:=evenGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
 have h2:=ha i (by omega)
 have h3:=hb i (by omega)
 have h4:a i*evenGauge a b i≠0:=by intro h;have hh:=congrArg (fun x=>x*(a i)⁻¹) h;grind
 grind
theorem gaugeT_nonzero (a b:Nat→F)(m:Nat)(hm:0<m)(ha:∀j,j<m→a j≠0)(hb:∀j,j<m→b j≠0):gaugeT a b m≠0:=by
 unfold gaugeT gaugeB next
 rw[if_pos (by omega),evenGauge]
 have h1:=oddGauge_nonzero a b (m-1) (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
 have h2:=hb (m-1) (by omega)
 intro h
 have hh:=congrArg (fun x=>x*(b (m-1))⁻¹) h;grind
theorem gauge_normalized_rim (a b:Nat→F)(m:Nat)(hm:0<m)(ha:∀j,j<m→a j≠0)(hb:∀j,j<m→b j≠0):
 (∀i,i<m→gaugeA a b i=1)∧(∀i,i<m→gaugeB a b m i=(if i=m-1 then gaugeT a b m else 1))∧gaugeT a b m≠0:=by
 refine ⟨?_,?_,gaugeT_nonzero a b m hm ha hb⟩
 · intro i hi;exact gaugeA_one a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
 · intro i hi
   by_cases h:i=m-1
   · subst i;rw[if_pos rfl];rfl
   · rw[if_neg h]
     exact gaugeB_one a b m i (by omega) (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
theorem evenGauge_product_ratio (a b:Nat→F)(i:Nat)(hb:∀j,j<i→b j≠0):
 evenGauge a b i=productPrefix a i/productPrefix b i:=by
 induction i with
 | zero=>change (1:F)=1/1;grind
 | succ i ih=>
   change a i*evenGauge a b i/b i=(productPrefix a i*a i)/(productPrefix b i*b i)
   rw[ih (fun j hj=>hb j (by omega))]
   have h1:=product_prefix_nonzero b i (fun j hj=>hb j (by omega))
   have h2:=hb i (by omega)
   have h3:=product_prefix_nonzero b (i+1) hb
   change productPrefix b i*b i≠0 at h3
   grind
theorem gaugeT_invariant (a b:Nat→F)(m:Nat)(hm:0<m)(ha:∀j,j<m→a j≠0)(hb:∀j,j<m→b j≠0):
 gaugeT a b m=productPrefix b m/productPrefix a m:=by
 unfold gaugeT gaugeB
 rw[oddGauge]
 unfold next
 rw[if_pos (by omega),evenGauge,evenGauge_product_ratio a b (m-1) (fun j hj=>hb j (by omega))]
 have he:m=(m-1)+1:=by omega
 have h1:productPrefix a (m-1)≠0:=product_prefix_nonzero _ _ (fun j hj=>ha j (by omega))
 have h2:productPrefix b (m-1)≠0:=product_prefix_nonzero _ _ (fun j hj=>hb j (by omega))
 have h3:=ha (m-1) (by omega)
 have h4:=hb (m-1) (by omega)
 have h5:productPrefix a m≠0:=product_prefix_nonzero a m ha
 rw[he] at h5 ⊢
 simp only[productPrefix] at h5 ⊢
 grind
def chooseFactor (b:Bool)(x:F):F:=if b then x else 1
theorem choose_factor_mul (b:Bool)(x y:F):chooseFactor b (x*y)=chooseFactor b x*chooseFactor b y:=by unfold chooseFactor;cases b <;> simp <;> grind
theorem prefix_product_mul (a b:Nat→F)(m:Nat):productPrefix (fun i=>a i*b i) m=productPrefix a m*productPrefix b m:=by
 induction m with
 | zero=>change (1:F)=1*1;grind
 | succ m ih=>rw[productPrefix,productPrefix,productPrefix,ih];grind
theorem prefix_product_congr (a b:Nat→F)(m:Nat)(h:∀i,i<m→a i=b i):productPrefix a m=productPrefix b m:=by
 induction m with
 | zero=>rfl
 | succ m ih=>rw[productPrefix,productPrefix,ih (fun i hi=>h i (by omega)),h m (by omega)]
theorem product_list_perm (l m:List F)(h:l.Perm m):prodList l=prodList m:=by
 induction h with
 | nil=>rfl
 | cons a _ ih=>rw[prodList,prodList,ih]
 | swap a b l=>simp only[prodList];grind
 | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem product_list_map_one (l:List Nat):prodList (l.map (fun _=>(1:F)))=1:=by
 induction l with
 | nil=>rfl
 | cons a as ih=>rw[List.map_cons,prodList,ih];grind
theorem product_indicator_single (l:List Nat)(h:l.Nodup)(i:Nat)(hi:i∈l)(a:Nat→F):
 prodList (l.map (fun s=>chooseFactor (decide (s=i)) (a s)))=a i:=by
 induction l with
 | nil=>cases hi
 | cons x xs ih=>
   obtain ⟨hn,hs⟩:=List.nodup_cons.mp h
   rw[List.map_cons,prodList]
   rcases List.mem_cons.mp hi with he|he
   · subst x
     have hh:(xs.map (fun s=>chooseFactor (decide (s=i)) (a s)))=xs.map (fun _=>1):=by
       apply List.map_congr_left;intro s hs
       have hn':s≠i:=by intro h;subst s;exact hn hs
       simp[chooseFactor,hn']
     rw[hh,product_list_map_one];simp[chooseFactor];grind
   · have hn':x≠i:=by intro h;subst x;exact hn he
     rw[ih hs he];simp[chooseFactor,hn'];grind
theorem prefix_product_single (m i:Nat)(hi:i<m)(a:Nat→F):
 productPrefix (fun s=>chooseFactor (decide (s=i)) (a s)) m=a i:=by
 rw[prod_prefix_range]
 exact product_indicator_single _ List.nodup_range i (List.mem_range.mpr hi) a
theorem next_lt (m i:Nat)(hi:i<m):next m i<m:=by unfold next;split <;> omega
theorem prev_lt (m i:Nat)(hi:i<m):prev m i<m:=by unfold prev;split <;> omega
theorem prev_next (m i:Nat)(_hi:i<m):prev m (next m i)=i:=by
 unfold next
 split
 · unfold prev;rw[if_pos rfl];omega
 · unfold prev;rw[if_neg (by omega)];omega
theorem next_prev (m i:Nat)(hi:i<m):next m (prev m i)=i:=by
 unfold prev
 split
 · unfold next;rw[if_pos (by omega)];omega
 · unfold next;rw[if_neg (by omega)];omega
theorem next_range_perm (m:Nat):((List.range m).map (next m)).Perm (List.range m):=by
 apply (List.perm_ext_iff_of_nodup (R04Finite.nodup_map_of_injective _ _ List.nodup_range (fun i j hi hj h=>by
   have he:=congrArg (prev m) h;rw[prev_next m i (List.mem_range.mp hi),prev_next m j (List.mem_range.mp hj)] at he;exact he)) List.nodup_range).mpr
 intro x;rw[List.mem_map]
 constructor
 · rintro ⟨i,hi,rfl⟩;exact List.mem_range.mpr (next_lt m i (List.mem_range.mp hi))
 · intro hx;exact ⟨prev m x,List.mem_range.mpr (prev_lt m x (List.mem_range.mp hx)),next_prev m x (List.mem_range.mp hx)⟩
theorem prefix_cyclic_shift (m:Nat)(a:Nat→F):
 productPrefix (fun i=>a (next m i)) m=productPrefix a m:=by
 rw[prod_prefix_range,prod_prefix_range]
 apply product_list_perm
 change ((List.range m).map (a∘next m)).Perm ((List.range m).map a)
 rw[←List.map_map]
 exact (next_range_perm m).map a
theorem prefix_b_even_shift (m:Nat)(b:Nat→Bool)(e:Nat→F):
 productPrefix (fun i=>chooseFactor (b i) (e (next m i))) m=
 productPrefix (fun i=>chooseFactor (b (prev m i)) (e i)) m:=by
 rw[←prefix_cyclic_shift m (fun i=>chooseFactor (b (prev m i)) (e i))]
 apply prefix_product_congr
 intro i hi;rw[prev_next m i hi]
theorem degree_factor (A B:Bool)(i s:Nat)(x:F)(h:indicator A+indicator B+pointInd i s=1):
 chooseFactor A x*chooseFactor B x*chooseFactor (decide (s=i)) x=x:=by
 unfold indicator pointInd at h
 unfold chooseFactor
 by_cases he:s=i <;> cases A <;> cases B <;> simp_all <;> grind
def matchingWeight (a b r c:Nat→F)(m i j:Nat):F:=
 r i*c j*productPrefix (fun s=>chooseFactor (aEdge i j s) (a s)*chooseFactor (bEdge i j s) (b s)) m
theorem gauge_multiplicative_constant (a b r c:Nat→F)(m i j:Nat)(hi:i<m)(hj:j<m):
 matchingWeight (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m i j=
 (productPrefix (evenGauge a b) m*productPrefix (oddGauge a b) m)*matchingWeight a b r c m i j:=by
 let e:=evenGauge a b
 let o:=oddGauge a b
 let A:=aEdge i j
 let B:=bEdge i j
 let E1:=fun s=>chooseFactor (A s) (e s)
 let E2:=fun s=>chooseFactor (B s) (e (next m s))
 let O1:=fun s=>chooseFactor (A s) (o s)
 let O2:=fun s=>chooseFactor (B s) (o s)
 let C0:=fun s=>chooseFactor (A s) (a s)*chooseFactor (B s) (b s)
 have hprod:productPrefix (fun s=>chooseFactor (A s) (gaugeA a b s)*chooseFactor (B s) (gaugeB a b m s)) m=
  productPrefix C0 m*productPrefix E1 m*productPrefix E2 m*productPrefix O1 m*productPrefix O2 m:=by
   have he:productPrefix (fun s=>chooseFactor (A s) (gaugeA a b s)*chooseFactor (B s) (gaugeB a b m s)) m=
     productPrefix (fun s=>C0 s*E1 s*E2 s*O1 s*O2 s) m:=by
     apply prefix_product_congr
     intro s _
     unfold gaugeA gaugeB C0 E1 E2 O1 O2 e o
     simp only[choose_factor_mul]
     grind
   rw[he,prefix_product_mul,prefix_product_mul,prefix_product_mul,prefix_product_mul]
 have hE:productPrefix E1 m*productPrefix E2 m*e i=productPrefix e m:=by
   rw[←prefix_product_single m i hi e]
   unfold E2
   rw[prefix_b_even_shift m B e]
   rw[←prefix_product_mul,←prefix_product_mul]
   apply prefix_product_congr
   intro s hs
   exact degree_factor (A s) (B (prev m s)) i s (e s) ((constructed_rim_matching m i j hi hj).2.2 s hs).2
 have hO:productPrefix O1 m*productPrefix O2 m*o j=productPrefix o m:=by
   rw[←prefix_product_single m j hj o]
   rw[←prefix_product_mul,←prefix_product_mul]
   apply prefix_product_congr
   intro s hs
   exact degree_factor (A s) (B s) j s (o s) ((constructed_rim_matching m i j hi hj).2.2 s hs).1
 unfold matchingWeight gaugeR gaugeC
 change (r i*e i)*(c j*o j)*productPrefix (fun s=>chooseFactor (A s) (gaugeA a b s)*chooseFactor (B s) (gaugeB a b m s)) m=
   (productPrefix e m*productPrefix o m)*(r i*c j*productPrefix C0 m)
 rw[hprod]
 grind
theorem gauge_matching_table (a b r c:Nat→F)(m i j:Nat)(hi:i<m)(hj:j<m)
 (ha:∀s,s<m→a s≠0)(hb:∀s,s<m→b s≠0):
 matchingWeight (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m i j=
 table (gaugeR a b r) (gaugeC a b c) (gaugeT a b m) i j:=by
 unfold matchingWeight
 rw[←matching_weight_table (gaugeR a b r) (gaugeC a b c) (gaugeT a b m) m i j hi hj]
 apply congrArg (fun z=>(gaugeR a b r i)*(gaugeC a b c j)*z)
 apply prefix_product_congr
 intro s hs
 have hnormal:=gauge_normalized_rim a b m (by omega) ha hb
 rw[hnormal.1 s hs,hnormal.2.1 s hs]
 unfold chooseFactor rimFactor
 by_cases h:s=m-1 <;> cases aEdge i j s <;> cases bEdge i j s <;> simp[h] <;> grind
theorem arbitrary_rim_matching_constant (a b r c:Nat→F)(m i j:Nat)(hi:i<m)(hj:j<m)
 (ha:∀s,s<m→a s≠0)(hb:∀s,s<m→b s≠0):
 table (gaugeR a b r) (gaugeC a b c) (gaugeT a b m) i j=
 (productPrefix (evenGauge a b) m*productPrefix (oddGauge a b) m)*matchingWeight a b r c m i j:=by
 rw[←gauge_matching_table a b r c m i j hi hj ha hb]
 exact gauge_multiplicative_constant a b r c m i j hi hj
def matchingTotal (a b r c:Nat→F)(m:Nat):F:=sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>matchingWeight a b r c m i j))
def normalizedMatching (a b r c:Nat→F)(m i j:Nat):F:=matchingWeight a b r c m i j/matchingTotal a b r c m
theorem gauge_constant_nonzero (a b:Nat→F)(m:Nat)(ha:∀s,s<m→a s≠0)(hb:∀s,s<m→b s≠0):
 productPrefix (evenGauge a b) m*productPrefix (oddGauge a b) m≠0:=by
 have h1:productPrefix (evenGauge a b) m≠0:=product_prefix_nonzero _ _ (fun i hi=>evenGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega)))
 have h2:productPrefix (oddGauge a b) m≠0:=product_prefix_nonzero _ _ (fun i hi=>oddGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega)))
 intro h;have hh:=congrArg (fun x=>x*(productPrefix (evenGauge a b) m)⁻¹) h;grind
theorem gauge_total_multiplies (a b r c:Nat→F)(m:Nat):
 matchingTotal (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m=
 (productPrefix (evenGauge a b) m*productPrefix (oddGauge a b) m)*matchingTotal a b r c m:=by
 unfold matchingTotal
 rw[←sumOn_mul_left]
 apply sumOn_congr
 intro i hi
 rw[←sumOn_mul_left]
 apply sumOn_congr
 intro j hj
 exact gauge_multiplicative_constant a b r c m i j (List.mem_range.mp hi) (List.mem_range.mp hj)
theorem normalized_matching_table (a b r c:Nat→F)(m i j:Nat)(hi:i<m)(hj:j<m)
 (ha:∀s,s<m→a s≠0)(hb:∀s,s<m→b s≠0)(hZ:matchingTotal a b r c m≠0):
 normalizedMatching a b r c m i j=
 table (fun i=>gaugeR a b r i/matchingTotal (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m)
   (gaugeC a b c) (gaugeT a b m) i j:=by
 unfold normalizedMatching
 have hZ1:=gauge_total_multiplies a b r c m
 unfold table
 have hw:=arbitrary_rim_matching_constant a b r c m i j hi hj ha hb
 unfold table at hw
 have hK:=gauge_constant_nonzero a b m ha hb
 have hZn:matchingTotal (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m≠0:=by rw[hZ1];intro h;have hh:=congrArg (fun x=>x*(productPrefix (evenGauge a b) m*productPrefix (oddGauge a b) m)⁻¹) h;grind
 grind
section Real
open R45ConvexHull R118RootCount
variable {G:Type}[Field G]
theorem real_image_mul (j:G→F)(hj:ScalarInclusion j)(a b:F)(ha:IsRealImage j a)(hb:IsRealImage j b):IsRealImage j (a*b):=by
 obtain ⟨a',rfl⟩:=ha;obtain ⟨b',rfl⟩:=hb
 exact ⟨a'*b',hj.mul a' b'⟩
theorem real_image_div (j:G→F)(hj:ScalarInclusion j)(a b:F)(ha:IsRealImage j a)(hb:IsRealImage j b):IsRealImage j (a/b):=by
 obtain ⟨a',rfl⟩:=ha;obtain ⟨b',rfl⟩:=hb
 exact ⟨a'/b',hj.div a' b'⟩
theorem real_image_one (j:G→F)(hj:ScalarInclusion j):IsRealImage j (1:F):=⟨1,hj.one⟩
theorem real_image_table_parameter (j:G→F)(hj:ScalarInclusion j)(r c:Nat→F)(t:F)(m:Nat)(hm:2≤m)
 (hr:∀i,i<m→r i≠0)(hc:∀i,i<m→c i≠0)(ht:t≠0)
 (hReal:∀i k,i<m→k<m→IsRealImage j (table r c t i k)):
 IsRealImage j t∧∃r' c':Nat→F,(∀i,i<m→IsRealImage j (r' i)∧r' i≠0)∧
 (∀i,i<m→IsRealImage j (c' i)∧c' i≠0)∧
 (∀i k,i<m→k<m→table r' c' t i k=table r c t i k):=by
 have h0:0<m:=by omega
 have h1:1<m:=by omega
 have hratio:=table_cross_ratio r c t (hr 0 h0) (hr 1 h1) (hc 0 h0) (hc 1 h1) ht
 have hInv:IsRealImage j (1/t):=by
   rw[←hratio]
   exact real_image_div j hj _ _ (real_image_mul j hj _ _ (hReal 0 0 h0 h0) (hReal 1 1 h1 h1))
       (real_image_mul j hj _ _ (hReal 0 1 h0 h1) (hReal 1 0 h1 h0))
 have hT:IsRealImage j t:=by
   have h:=real_image_div j hj 1 (1/t) (real_image_one j hj) hInv
   have he:1/(1/t)=t:=by
     have hInv':1/t≠0:=by grind
     grind
   rw[he] at h;exact h
 let r':Nat→F:=fun i=>table r c t i 0/(if 0<i then t else 1)
 let c':Nat→F:=fun k=>table r c t 0 k/table r c t 0 0
 have hrEq:∀i,r' i=r i*c 0:=by
   intro i;unfold r' table
   have hn:(if 0<i then t else 1)≠0:=by split <;> grind
   grind
 have hcEq:∀k,c' k=c k/c 0:=by
   intro k;unfold c' table
   simp
   have hR:=hr 0 h0
   have hC:=hc 0 h0
   have hprod:r 0*c 0≠0:=by intro h;have hh:=congrArg (fun x=>x*(r 0)⁻¹) h;grind
   grind
 refine ⟨hT,r',c',?_,?_,?_⟩
 · intro i hi
   have hReal':IsRealImage j (if 0<i then t else 1):=by split;exact hT;exact real_image_one j hj
   refine ⟨real_image_div j hj _ _ (hReal i 0 hi h0) hReal',?_⟩
   rw[hrEq i]
   have hh:=hr i hi
   have hh2:=hc 0 h0
   intro hz;have hz':=congrArg (fun x=>x*(c 0)⁻¹) hz;grind
 · intro i hi
   refine ⟨real_image_div j hj _ _ (hReal 0 i h0 hi) (hReal 0 0 h0 h0),?_⟩
   rw[hcEq i];have h1:=hc i hi;have h2:=hc 0 h0;grind
 · intro i k hi hk
   unfold table;rw[hrEq i,hcEq k];have h:=hc 0 h0;grind
theorem real_parameter_table (j:G→F)(hj:ScalarInclusion j)(r c:Nat→F)(t:F)(m:Nat)
 (hr:∀i,i<m→IsRealImage j (r i))(hc:∀i,i<m→IsRealImage j (c i))(ht:IsRealImage j t):
 ∀i k,i<m→k<m→IsRealImage j (table r c t i k):=by
 intro i k hi hk
 unfold table
 apply real_image_mul j hj
 · exact real_image_mul j hj _ _ (hr i hi) (hc k hk)
 · split
   · exact ht
   · exact real_image_one j hj
theorem real_table_iff_real_parameters (j:G→F)(hj:ScalarInclusion j)(r c:Nat→F)(t:F)(m:Nat)(hm:2≤m)
 (hr:∀i,i<m→r i≠0)(hc:∀i,i<m→c i≠0)(ht:t≠0):
 (∀i k,i<m→k<m→IsRealImage j (table r c t i k))↔
 (IsRealImage j t∧∃r' c':Nat→F,(∀i,i<m→IsRealImage j (r' i)∧r' i≠0)∧
 (∀i,i<m→IsRealImage j (c' i)∧c' i≠0)∧(∀i k,i<m→k<m→table r' c' t i k=table r c t i k)):=by
 constructor
 · exact real_image_table_parameter j hj r c t m hm hr hc ht
 · rintro ⟨htreal,r',c',hr',hc',he⟩
   intro i k hi hk
   rw[←he i k hi hk]
   exact real_parameter_table j hj r' c' t m (fun i hi=>(hr' i hi).1) (fun i hi=>(hc' i hi).1) htreal i k hi hk
end Real
def canonicalB (m:Nat)(t:F)(s:Nat):F:=if s=m-1 then t else 1
theorem canonical_matching_weight (r c:Nat→F)(m i j:Nat)(hi:i<m)(hj:j<m)(t:F):
 matchingWeight (fun _=>1) (canonicalB m t) r c m i j=table r c t i j:=by
 unfold matchingWeight
 rw[←matching_weight_table r c t m i j hi hj]
 apply congrArg (fun z=>r i*c j*z)
 apply prefix_product_congr
 intro s hs
 unfold chooseFactor canonicalB rimFactor
 by_cases h:s=m-1 <;> cases aEdge i j s <;> cases bEdge i j s <;> simp[h] <;> grind
theorem canonical_total (r c:Nat→F)(m:Nat)(t:F):matchingTotal (fun _=>1) (canonicalB m t) r c m=sumOn (List.range m) (rowSum r c t m):=by
 unfold matchingTotal rowSum
 apply sumOn_congr;intro i hi;apply sumOn_congr;intro j hj
 exact canonical_matching_weight r c m i j (List.mem_range.mp hi) (List.mem_range.mp hj) t
theorem canonical_realizes_normalized_table (r c:Nat→F)(m i j:Nat)(hi:i<m)(hj:j<m)(t:F)
 (hN:sumOn (List.range m) (rowSum r c t m)=1):
 normalizedMatching (fun _=>1) (canonicalB m t) r c m i j=table r c t i j:=by
 unfold normalizedMatching
 rw[canonical_matching_weight r c m i j hi hj,canonical_total r c m t,hN];grind
theorem canonical_parameters_nonzero (a b r c:Nat→F)(m:Nat)(hm:0<m)
 (ha:∀s,s<m→a s≠0)(hb:∀s,s<m→b s≠0)(hr:∀s,s<m→r s≠0)(hc:∀s,s<m→c s≠0)(hZ:matchingTotal a b r c m≠0):
 let Z:=matchingTotal (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m
 (∀i,i<m→gaugeR a b r i/Z≠0)∧(∀i,i<m→gaugeC a b c i≠0)∧gaugeT a b m≠0:=by
 dsimp only
 have hK:=gauge_constant_nonzero a b m ha hb
 have hZn:matchingTotal (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m≠0:=by rw[gauge_total_multiplies];intro h;have hh:=congrArg (fun x=>x*(productPrefix (evenGauge a b) m*productPrefix (oddGauge a b) m)⁻¹) h;grind
 refine ⟨?_,?_,gaugeT_nonzero a b m hm ha hb⟩
 · intro i hi
   unfold gaugeR at hZn ⊢
   have he:=evenGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have hh:=hr i hi
   grind
 · intro i hi
   unfold gaugeC
   have he:=oddGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have hh:=hc i hi
   intro h;have hh':=congrArg (fun x=>x*(c i)⁻¹) h;grind
theorem every_rim_weight_table_is_canonical (a b r c:Nat→F)(m:Nat)(hm:0<m)
 (ha:∀s,s<m→a s≠0)(hb:∀s,s<m→b s≠0)(hr:∀s,s<m→r s≠0)(hc:∀s,s<m→c s≠0)(hZ:matchingTotal a b r c m≠0):
 ∃rr cc:Nat→F,∃t:F,t≠0∧(∀i,i<m→rr i≠0∧cc i≠0)∧
 (∀i j,i<m→j<m→normalizedMatching a b r c m i j=table rr cc t i j)∧sumOn (List.range m) (rowSum rr cc t m)=1:=by
 let Z:=matchingTotal (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m
 let rr:=fun i=>gaugeR a b r i/Z
 let cc:=gaugeC a b c
 let t:=gaugeT a b m
 have h:=canonical_parameters_nonzero a b r c m hm ha hb hr hc hZ
 have he:∀i j,i<m→j<m→normalizedMatching a b r c m i j=table rr cc t i j:=fun i j hi hj=>normalized_matching_table a b r c m i j hi hj ha hb hZ
 refine ⟨rr,cc,t,h.2.2,fun i hi=>⟨h.1 i hi,h.2.1 i hi⟩,he,?_⟩
 have hh:sumOn (List.range m) (rowSum rr cc t m)=sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>normalizedMatching a b r c m i j)):=by
   apply sumOn_congr;intro i hi;unfold rowSum;apply sumOn_congr;intro j hj;exact (he i j (List.mem_range.mp hi) (List.mem_range.mp hj)).symm
 rw[hh]
 unfold normalizedMatching
 have hl:(fun i:Nat=>sumOn (List.range m) (fun j=>matchingWeight a b r c m i j/matchingTotal a b r c m))=
   (fun i=>sumOn (List.range m) (fun j=>matchingWeight a b r c m i j)*(1/matchingTotal a b r c m)):=by
     funext i
     have hf:(fun j:Nat=>matchingWeight a b r c m i j/matchingTotal a b r c m)=(fun j=>matchingWeight a b r c m i j*(1/matchingTotal a b r c m)):=by funext j;grind
     rw[hf,sumOn_mul_right]
 rw[hl,sumOn_mul_right]
 change matchingTotal a b r c m*(1/matchingTotal a b r c m)=1
 grind
def NonzeroRim (a b r c:Nat→F)(m:Nat):Prop:=
 (∀i,i<m→a i≠0∧b i≠0∧r i≠0∧c i≠0)∧matchingTotal a b r c m≠0
def GaugeEquivalent (a b r c a' b' r' c':Nat→F)(m:Nat):Prop:=
 ∃e o:Nat→F,∃hE hO:F,hE≠0∧hO≠0∧(∀i,i<m→e i≠0∧o i≠0)∧
 ∀i,i<m→a' i=a i*e i*o i∧b' i=b i*o i*e (next m i)∧r' i=r i*e i*hE∧c' i=c i*o i*hO
theorem equal_normalized_tables_gauge (a b r c a' b' r' c':Nat→F)(m:Nat)(hm:2≤m)
 (h:NonzeroRim a b r c m)(h':NonzeroRim a' b' r' c' m)
 (he:∀i j,i<m→j<m→normalizedMatching a b r c m i j=normalizedMatching a' b' r' c' m i j):
 GaugeEquivalent a b r c a' b' r' c' m:=by
 let Z:=matchingTotal (gaugeA a b) (gaugeB a b m) (gaugeR a b r) (gaugeC a b c) m
 let Z':=matchingTotal (gaugeA a' b') (gaugeB a' b' m) (gaugeR a' b' r') (gaugeC a' b' c') m
 let rr:=fun i=>gaugeR a b r i/Z
 let cc:=gaugeC a b c
 let t:=gaugeT a b m
 let rr':=fun i=>gaugeR a' b' r' i/Z'
 let cc':=gaugeC a' b' c'
 let t':=gaugeT a' b' m
 have ha:∀i,i<m→a i≠0:=fun i hi=>(h.1 i hi).1
 have hb:∀i,i<m→b i≠0:=fun i hi=>(h.1 i hi).2.1
 have hr:∀i,i<m→r i≠0:=fun i hi=>(h.1 i hi).2.2.1
 have hc:∀i,i<m→c i≠0:=fun i hi=>(h.1 i hi).2.2.2
 have ha':∀i,i<m→a' i≠0:=fun i hi=>(h'.1 i hi).1
 have hb':∀i,i<m→b' i≠0:=fun i hi=>(h'.1 i hi).2.1
 have hr':∀i,i<m→r' i≠0:=fun i hi=>(h'.1 i hi).2.2.1
 have hc':∀i,i<m→c' i≠0:=fun i hi=>(h'.1 i hi).2.2.2
 have hn:=canonical_parameters_nonzero a b r c m (by omega) ha hb hr hc h.2
 have hn':=canonical_parameters_nonzero a' b' r' c' m (by omega) ha' hb' hr' hc' h'.2
 have hnorm:∀i j,i<m→j<m→table rr cc t i j=normalizedMatching a b r c m i j:=fun i j hi hj=>(normalized_matching_table a b r c m i j hi hj ha hb h.2).symm
 have hnorm':∀i j,i<m→j<m→normalizedMatching a' b' r' c' m i j=table rr' cc' t' i j:=fun i j hi hj=>normalized_matching_table a' b' r' c' m i j hi hj ha' hb' h'.2
 have htab:∀i j,i<m→j<m→table rr cc t i j=table rr' cc' t' i j:=fun i j hi hj=>(hnorm i j hi hj).trans ((he i j hi hj).trans (hnorm' i j hi hj))
 obtain ⟨ht,α,hα,hrr,hcc⟩:=table_same_gauge rr cc rr' cc' t t' m hm hn.1 hn.2.1 hn'.1 hn'.2.1 hn.2.2 hn'.2.2 htab
 have hZ:Z≠0:=by
   unfold Z;rw[gauge_total_multiplies]
   have hK:=gauge_constant_nonzero a b m ha hb
   have hZ:=h.2
   intro h;have hh:=congrArg (fun x=>x*(productPrefix (evenGauge a b) m*productPrefix (oddGauge a b) m)⁻¹) h;grind
 have hZ':Z'≠0:=by
   unfold Z';rw[gauge_total_multiplies]
   have hK:=gauge_constant_nonzero a' b' m ha' hb'
   have hZ:=h'.2
   intro h;have hh:=congrArg (fun x=>x*(productPrefix (evenGauge a' b') m*productPrefix (oddGauge a' b') m)⁻¹) h;grind
 let e:=fun i=>evenGauge a b i/evenGauge a' b' i
 let o:=fun i=>oddGauge a b i/oddGauge a' b' i
 let hE:=α*Z'/Z
 let hO:=1/α
 refine ⟨e,o,hE,hO,?_,?_,?_,?_⟩
 · unfold hE;grind
 · unfold hO;grind
 · intro i hi
   have he1:=evenGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have he2:=evenGauge_nonzero a' b' i (fun j hj=>ha' j (by omega)) (fun j hj=>hb' j (by omega))
   have ho1:=oddGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have ho2:=oddGauge_nonzero a' b' i (fun j hj=>ha' j (by omega)) (fun j hj=>hb' j (by omega))
   unfold e o;constructor <;> grind
 · intro i hi
   have he1:=evenGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have he2:=evenGauge_nonzero a' b' i (fun j hj=>ha' j (by omega)) (fun j hj=>hb' j (by omega))
   have ho1:=oddGauge_nonzero a b i (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have ho2:=oddGauge_nonzero a' b' i (fun j hj=>ha' j (by omega)) (fun j hj=>hb' j (by omega))
   have hnex:=next_lt m i hi
   have hne1:=evenGauge_nonzero a b (next m i) (fun j hj=>ha j (by omega)) (fun j hj=>hb j (by omega))
   have hne2:=evenGauge_nonzero a' b' (next m i) (fun j hj=>ha' j (by omega)) (fun j hj=>hb' j (by omega))
   have hnor:=gauge_normalized_rim a b m (by omega) ha hb
   have hnor':=gauge_normalized_rim a' b' m (by omega) ha' hb'
   have hga:=hnor.1 i hi
   have hga':=hnor'.1 i hi
   have hgb:=hnor.2.1 i hi
   have hgb':=hnor'.2.1 i hi
   change gaugeB a b m i=(if i=m-1 then t else 1) at hgb
   change gaugeB a' b' m i=(if i=m-1 then t' else 1) at hgb'
   rw[←ht] at hgb'
   have hR:=hrr i hi
   have hC:=hcc i hi
   unfold rr rr' gaugeR at hR
   unfold cc cc' gaugeC at hC
   unfold gaugeA at hga hga'
   unfold gaugeB at hgb hgb'
   unfold e o hE hO
   refine ⟨?_,?_,?_,?_⟩ <;> grind
theorem arbitrary_vertex_gauge_constant (a b r c e o:Nat→F)(hE hO:F)(m i j:Nat)(hi:i<m)(hj:j<m):
 matchingWeight (fun i=>a i*e i*o i) (fun i=>b i*o i*e (next m i)) (fun i=>r i*e i*hE) (fun i=>c i*o i*hO) m i j=
 (productPrefix e m*productPrefix o m*hE*hO)*matchingWeight a b r c m i j:=by
 let A:=aEdge i j
 let B:=bEdge i j
 let E1:=fun s=>chooseFactor (A s) (e s)
 let E2:=fun s=>chooseFactor (B s) (e (next m s))
 let O1:=fun s=>chooseFactor (A s) (o s)
 let O2:=fun s=>chooseFactor (B s) (o s)
 let C0:=fun s=>chooseFactor (A s) (a s)*chooseFactor (B s) (b s)
 have hprod:productPrefix (fun s=>chooseFactor (A s) (a s*e s*o s)*chooseFactor (B s) (b s*o s*e (next m s))) m=
  productPrefix C0 m*productPrefix E1 m*productPrefix E2 m*productPrefix O1 m*productPrefix O2 m:=by
   have he:productPrefix (fun s=>chooseFactor (A s) (a s*e s*o s)*chooseFactor (B s) (b s*o s*e (next m s))) m=
     productPrefix (fun s=>C0 s*E1 s*E2 s*O1 s*O2 s) m:=by
     apply prefix_product_congr
     intro s _
     unfold C0 E1 E2 O1 O2
     simp only[choose_factor_mul]
     grind
   rw[he,prefix_product_mul,prefix_product_mul,prefix_product_mul,prefix_product_mul]
 have hEprod:productPrefix E1 m*productPrefix E2 m*e i=productPrefix e m:=by
   rw[←prefix_product_single m i hi e]
   unfold E2
   rw[prefix_b_even_shift m B e]
   rw[←prefix_product_mul,←prefix_product_mul]
   apply prefix_product_congr
   intro s hs
   exact degree_factor (A s) (B (prev m s)) i s (e s) ((constructed_rim_matching m i j hi hj).2.2 s hs).2
 have hOprod:productPrefix O1 m*productPrefix O2 m*o j=productPrefix o m:=by
   rw[←prefix_product_single m j hj o]
   rw[←prefix_product_mul,←prefix_product_mul]
   apply prefix_product_congr
   intro s hs
   exact degree_factor (A s) (B s) j s (o s) ((constructed_rim_matching m i j hi hj).2.2 s hs).1
 unfold matchingWeight
 change (r i*e i*hE)*(c j*o j*hO)*productPrefix (fun s=>chooseFactor (A s) (a s*e s*o s)*chooseFactor (B s) (b s*o s*e (next m s))) m=
   (productPrefix e m*productPrefix o m*hE*hO)*(r i*c j*productPrefix C0 m)
 rw[hprod]
 grind
theorem gauge_equivalent_tables (a b r c a' b' r' c':Nat→F)(m:Nat)
 (h:NonzeroRim a b r c m)(h':NonzeroRim a' b' r' c' m)
 (hg:GaugeEquivalent a b r c a' b' r' c' m):
 ∀i j,i<m→j<m→normalizedMatching a b r c m i j=normalizedMatching a' b' r' c' m i j:=by
 obtain ⟨e,o,hE,hO,he,ho,hen,hg⟩:=hg
 let K:=productPrefix e m*productPrefix o m*hE*hO
 have hK:K≠0:=by
   have h1:=product_prefix_nonzero e m (fun i hi=>(hen i hi).1)
   have h2:=product_prefix_nonzero o m (fun i hi=>(hen i hi).2)
   unfold K
   intro h;have hh:=congrArg (fun x=>x*(productPrefix e m)⁻¹*(productPrefix o m)⁻¹*hE⁻¹) h;grind
 have hw:∀i j,i<m→j<m→matchingWeight a' b' r' c' m i j=K*matchingWeight a b r c m i j:=by
   intro i j hi hj
   have hh:=arbitrary_vertex_gauge_constant a b r c e o hE hO m i j hi hj
   rw[←hh]
   unfold matchingWeight
   have hprod:productPrefix (fun s=>chooseFactor (aEdge i j s) (a' s)*chooseFactor (bEdge i j s) (b' s)) m=
     productPrefix (fun s=>chooseFactor (aEdge i j s) (a s*e s*o s)*chooseFactor (bEdge i j s) (b s*o s*e (next m s))) m:=by
      apply prefix_product_congr
      intro s hs
      rw[(hg s hs).1,(hg s hs).2.1]
   rw[(hg i hi).2.2.1,(hg j hj).2.2.2,hprod]
 have htot:matchingTotal a' b' r' c' m=K*matchingTotal a b r c m:=by
   unfold matchingTotal
   rw[←sumOn_mul_left]
   apply sumOn_congr;intro i hi;rw[←sumOn_mul_left];apply sumOn_congr;intro j hj
   exact hw i j (List.mem_range.mp hi) (List.mem_range.mp hj)
 intro i j hi hj
 unfold normalizedMatching
 rw[hw i j hi hj,htot]
 have h1:=h.2
 have h2:=h'.2
 rw[htot] at h2
 grind
theorem gauge_iff_same_table (a b r c a' b' r' c':Nat→F)(m:Nat)(hm:2≤m)
 (h:NonzeroRim a b r c m)(h':NonzeroRim a' b' r' c' m):
 GaugeEquivalent a b r c a' b' r' c' m↔∀i j,i<m→j<m→normalizedMatching a b r c m i j=normalizedMatching a' b' r' c' m i j:=
 ⟨gauge_equivalent_tables a b r c a' b' r' c' m h h',equal_normalized_tables_gauge a b r c a' b' r' c' m hm h h'⟩
section RealGauge
open R45ConvexHull R118RootCount
variable {G:Type}[Field G]
def AllRealRim (j:G→F)(a b r c:Nat→F)(m:Nat):Prop:=∀i,i<m→IsRealImage j (a i)∧IsRealImage j (b i)∧IsRealImage j (r i)∧IsRealImage j (c i)
def RealGaugeClass (j:G→F)(a b r c:Nat→F)(m:Nat):Prop:=
 ∃a' b' r' c':Nat→F,NonzeroRim a' b' r' c' m∧AllRealRim j a' b' r' c' m∧GaugeEquivalent a b r c a' b' r' c' m
theorem real_image_add (j:G→F)(hj:ScalarInclusion j)(a b:F)(ha:IsRealImage j a)(hb:IsRealImage j b):IsRealImage j (a+b):=by
 obtain ⟨a',rfl⟩:=ha;obtain ⟨b',rfl⟩:=hb
 exact ⟨a'+b',hj.add a' b'⟩
theorem real_image_prefix_prod (j:G→F)(hj:ScalarInclusion j)(a:Nat→F)(m:Nat)(h:∀i,i<m→IsRealImage j (a i)):
 IsRealImage j (productPrefix a m):=by
 induction m with
 | zero=>exact real_image_one j hj
 | succ m ih=>
   rw[productPrefix]
   exact real_image_mul j hj _ _ (ih (fun i hi=>h i (by omega))) (h m (by omega))
theorem real_image_sum {α:Type}(j:G→F)(hj:ScalarInclusion j)(l:List α)(a:α→F)(h:∀i,i∈l→IsRealImage j (a i)):
 IsRealImage j (sumOn l a):=by
 induction l with
 | nil=>exact ⟨0,hj.zero⟩
 | cons i l ih=>rw[sumOn];exact real_image_add j hj _ _ (h i (by simp)) (ih (fun x hx=>h x (by simp[hx])))
theorem real_image_matching_weight (j:G→F)(hj:ScalarInclusion j)(a b r c:Nat→F)(m i k:Nat)(hi:i<m)(hk:k<m)
 (h:AllRealRim j a b r c m):IsRealImage j (matchingWeight a b r c m i k):=by
 unfold matchingWeight
 apply real_image_mul j hj
 · exact real_image_mul j hj _ _ (h i hi).2.2.1 (h k hk).2.2.2
 · apply real_image_prefix_prod j hj
   intro s hs
   apply real_image_mul j hj
   · unfold chooseFactor;split;exact (h s hs).1;exact real_image_one j hj
   · unfold chooseFactor;split;exact (h s hs).2.1;exact real_image_one j hj
theorem real_image_normalized_matching (j:G→F)(hj:ScalarInclusion j)(a b r c:Nat→F)(m i k:Nat)(hi:i<m)(hk:k<m)
 (h:AllRealRim j a b r c m):IsRealImage j (normalizedMatching a b r c m i k):=by
 unfold normalizedMatching matchingTotal
 apply real_image_div j hj
 · exact real_image_matching_weight j hj a b r c m i k hi hk h
 · apply real_image_sum j hj
   intro i hi
   apply real_image_sum j hj
   intro k hk
   exact real_image_matching_weight j hj a b r c m i k (List.mem_range.mp hi) (List.mem_range.mp hk) h
theorem normalized_table_real_iff_real_gauge (j:G→F)(hj:ScalarInclusion j)(a b r c:Nat→F)(m:Nat)(hm:2≤m)
 (h:NonzeroRim a b r c m):
 (∀i k,i<m→k<m→IsRealImage j (normalizedMatching a b r c m i k))↔RealGaugeClass j a b r c m:=by
 constructor
 · intro hreal
   obtain ⟨rr,cc,t,ht,hn,he,hN⟩:=every_rim_weight_table_is_canonical a b r c m (by omega)
     (fun i hi=>(h.1 i hi).1) (fun i hi=>(h.1 i hi).2.1) (fun i hi=>(h.1 i hi).2.2.1) (fun i hi=>(h.1 i hi).2.2.2) h.2
   have hrealTable:∀i k,i<m→k<m→IsRealImage j (table rr cc t i k):=by
     intro i k hi hk;rw[←he i k hi hk];exact hreal i k hi hk
   obtain ⟨htreal,r',c',hr',hc',he'⟩:=(real_table_iff_real_parameters j hj rr cc t m hm (fun i hi=>(hn i hi).1) (fun i hi=>(hn i hi).2) ht).mp hrealTable
   have hN':sumOn (List.range m) (rowSum r' c' t m)=1:=by
     rw[←hN]
     apply sumOn_congr;intro i hi;unfold rowSum;apply sumOn_congr;intro k hk;exact he' i k (List.mem_range.mp hi) (List.mem_range.mp hk)
   let a':Nat→F:=fun _=>1
   let b':=canonicalB m t
   have hnon:NonzeroRim a' b' r' c' m:=by
     constructor
     · intro i hi
       have hb:b' i≠0:=by unfold b' canonicalB;split <;> grind
       exact ⟨by unfold a';grind,hb,(hr' i hi).2,(hc' i hi).2⟩
     · unfold a' b';rw[canonical_total r' c' m t,hN'];grind
   have hre:AllRealRim j a' b' r' c' m:=by
     intro i hi
     have hb:IsRealImage j (b' i):=by unfold b' canonicalB;split;exact htreal;exact real_image_one j hj
     exact ⟨real_image_one j hj,hb,(hr' i hi).1,(hc' i hi).1⟩
   have heq:∀i k,i<m→k<m→normalizedMatching a b r c m i k=normalizedMatching a' b' r' c' m i k:=by
     intro i k hi hk
     rw[he i k hi hk,←he' i k hi hk]
     exact (canonical_realizes_normalized_table r' c' m i k hi hk t hN').symm
   exact ⟨a',b',r',c',hnon,hre,equal_normalized_tables_gauge a b r c a' b' r' c' m hm h hnon heq⟩
 · rintro ⟨a',b',r',c',hn,hreal,hg⟩
   intro i k hi hk
   rw[gauge_equivalent_tables a b r c a' b' r' c' m h hn hg i k hi hk]
   exact real_image_normalized_matching j hj a' b' r' c' m i k hi hk hreal
end RealGauge
def normalizedRow (a b r c:Nat→F)(m i:Nat):F:=sumOn (List.range m) (fun j=>normalizedMatching a b r c m i j)
def normalizedCol (a b r c:Nat→F)(m j:Nat):F:=sumOn (List.range m) (fun i=>normalizedMatching a b r c m i j)
def normalizedTriangular (a b r c:Nat→F)(m:Nat):F:=sumOn (List.range m) (fun i=>sumOn (List.range m) (fun j=>if j<i then normalizedMatching a b r c m i j else 0))
def OriginalSymTarget (m:Nat)(W:FiniteTable m F):Prop:=
 ∃a b r c:Nat→F,NonzeroRim a b r c m∧
 (∀i,i<m→normalizedRow a b r c m i=1/(m:F)∧normalizedCol a b r c m i=1/(m:F))∧
 normalizedTriangular a b r c m=((m:F)-1)/(2*(m:F))∧∀i j:Fin m,W i j=normalizedMatching a b r c m i.val j.val
theorem original_canonical_marginals (a b r c rr cc:Nat→F)(t:F)(m:Nat)
 (he:∀i j,i<m→j<m→normalizedMatching a b r c m i j=table rr cc t i j):
 (∀i,i<m→normalizedRow a b r c m i=rowSum rr cc t m i∧normalizedCol a b r c m i=colSum rr cc t m i)∧
 normalizedTriangular a b r c m=triangular rr cc t m:=by
 constructor
 · intro i hi
   constructor
   · unfold normalizedRow rowSum;apply sumOn_congr;intro j hj;exact he i j hi (List.mem_range.mp hj)
   · unfold normalizedCol colSum;apply sumOn_congr;intro j hj;exact he j i (List.mem_range.mp hj) hi
 · unfold normalizedTriangular triangular;apply sumOn_congr;intro i hi;apply sumOn_congr;intro j hj
   rw[he i j (List.mem_range.mp hi) (List.mem_range.mp hj)]
theorem original_sym_target_iff (m:Nat)(hm:2≤m)(hcast:(m:F)≠0)(W:FiniteTable m F):
 OriginalSymTarget m W↔IsSymmetricTarget m W:=by
 constructor
 · rintro ⟨a,b,r,c,h,hRC,hT,hW⟩
   obtain ⟨rr,cc,t,ht,hn,he,hN⟩:=every_rim_weight_table_is_canonical a b r c m (by omega)
     (fun i hi=>(h.1 i hi).1) (fun i hi=>(h.1 i hi).2.1) (fun i hi=>(h.1 i hi).2.2.1) (fun i hi=>(h.1 i hi).2.2.2) h.2
   have hmar:=original_canonical_marginals a b r c rr cc t m he
   exact ⟨rr,cc,t,ht,fun i hi=>⟨((hmar.1 i hi).1).symm.trans (hRC i hi).1,((hmar.1 i hi).2).symm.trans (hRC i hi).2⟩,hmar.2.symm.trans hT,
     fun i j=>(hW i j).trans (he i.val j.val i.isLt j.isLt)⟩
 · rintro ⟨r,c,t,ht,hRC,hT,hW⟩
   have hN:sumOn (List.range m) (rowSum r c t m)=1:=by
     have he:sumOn (List.range m) (rowSum r c t m)=sumOn (List.range m) (fun _=>1/(m:F)):=by
       apply sumOn_congr;intro i hi;exact (hRC i (List.mem_range.mp hi)).1
     rw[he,sumOn_const,List.length_range];grind
   let a:Nat→F:=fun _=>1
   let b:=canonicalB m t
   have hn:NonzeroRim a b r c m:=by
     constructor
     · intro i hi
       have hb:b i≠0:=by unfold b canonicalB;split <;> grind
       have hr:r i≠0:=by
         intro h
         have hh:=(hRC i hi).1
         rw[row_formula r c t m i (by omega),h] at hh
         grind
       have hc:c i≠0:=by
         intro h
         have hh:=(hRC i hi).2
         rw[column_formula r c t m i hi,h] at hh
         grind
       exact ⟨by unfold a;grind,hb,hr,hc⟩
     · unfold a b;rw[canonical_total r c m t,hN];grind
   have he:∀i j,i<m→j<m→normalizedMatching a b r c m i j=table r c t i j:=fun i j hi hj=>canonical_realizes_normalized_table r c m i j hi hj t hN
   have hmar:=original_canonical_marginals a b r c r c t m he
   exact ⟨a,b,r,c,hn,fun i hi=>⟨(hmar.1 i hi).1.trans (hRC i hi).1,(hmar.1 i hi).2.trans (hRC i hi).2⟩,
     hmar.2.trans hT,fun i j=>(hW i j).trans (he i.val j.val i.isLt j.isLt).symm⟩
section Count
open R45ConvexHull R118RootCount
variable {G:Type}[Field G][LE G][LT G][Std.IsLinearOrder G][Std.LawfulOrderLT G][OrderedRing G]
theorem exact_original_symmetric_gauge_classes (j:G→F)(hj:ScalarInclusion j)(m:Nat)(hm:2≤m)
 (hcast:(m:F)≠0)(hcast1:(m:F)-1≠0)(hcast2:(m:F)+1≠0)(h2:(2:F)≠0)(roots:List F)(hs:SplitSymG m roots):
 ∃tables:List (FiniteTable m F),tables.Nodup∧tables.length=m-1∧
 (∀W,W∈tables↔OriginalSymTarget m W)∧
 (open Classical in (tables.filter (fun W=>decide (IsRealTable j W))).length=(if m%2=1 then 2 else 1))∧
 (open Classical in (tables.filter (fun W=>decide (¬IsRealTable j W))).length=(if m%2=1 then m-3 else m-2))∧
 (∀a b r c a' b' r' c':Nat→F,NonzeroRim a b r c m→NonzeroRim a' b' r' c' m→
   (GaugeEquivalent a b r c a' b' r' c' m↔∀i k,i<m→k<m→normalizedMatching a b r c m i k=normalizedMatching a' b' r' c' m i k))∧
 (∀a b r c:Nat→F,NonzeroRim a b r c m→
   (IsRealTable j (fun i k:Fin m=>normalizedMatching a b r c m i.val k.val)↔RealGaugeClass j a b r c m)):=by
 obtain ⟨l,hnd,hl,hmem,Hr,Hn⟩:=exact_symmetric_target_tables j hj m hm hcast hcast1 hcast2 h2 roots hs
 refine ⟨l,hnd,hl,fun W=>(hmem W).trans (original_sym_target_iff m hm hcast W).symm,Hr,Hn,?_,?_⟩
 · intro a b r c a' b' r' c' h h';exact gauge_iff_same_table a b r c a' b' r' c' m hm h h'
 · intro a b r c h
   rw[←normalized_table_real_iff_real_gauge j hj a b r c m hm h]
   constructor
   · intro he i k hi hk;exact he ⟨i,hi⟩ ⟨k,hk⟩
   · intro he i k;exact he i.val k.val i.isLt k.isLt
end Count
#print axioms exact_original_symmetric_gauge_classes
#print axioms normalized_table_real_iff_real_gauge
#print axioms gauge_iff_same_table
#print axioms equal_normalized_tables_gauge
#print axioms every_rim_weight_table_is_canonical
#print axioms real_table_iff_real_parameters
#print axioms normalized_matching_table
#print axioms arbitrary_rim_matching_constant
#print axioms gauge_multiplicative_constant
#print axioms gauge_normalized_rim
#print axioms gaugeT_invariant
end R118Gauge

