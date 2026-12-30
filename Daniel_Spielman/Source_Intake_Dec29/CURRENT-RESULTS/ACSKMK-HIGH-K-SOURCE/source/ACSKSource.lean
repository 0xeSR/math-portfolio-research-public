import ACSKProbability
namespace ACSK
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Exactly the statistics used by SM2.3 for one neighboring vertex:
aggregate multi-edge weight and actual multiplicity. -/
structure Group (V:Type*) where
  vertex : V
  weight : ℝ
  multiplicity : ℕ

def total {V:Type*}(gs:List (Group V)):ℝ:=(gs.map Group.weight).sum

def selectedWeight {V:Type*}(gs:List (Group V))(P:V→Prop):ℝ:=
  (gs.map (fun g=>if P g.vertex then g.weight else 0)).sum

/-- Source SM2.3 line 17: choose a later vertex proportional to its
aggregate incident weight, not uniformly over vertices or over groups. -/
def recipientLaw {V:Type*}(tail:List (Group V)):Law V:=
  tail.map (fun g=>(g.vertex,g.weight/total tail))

def copies {V:Type*}(k:ℕ)(g:Group V):ℕ:=min g.multiplicity k

def newWeight {V:Type*}(k:ℕ)(d:ℝ)(g:Group V)(tail:List (Group V)):ℝ:=
  g.weight/(copies k g:ℝ)*total tail/d

lemma total_nonneg {V:Type*}(gs:List (Group V))(h:∀g∈gs,0≤g.weight):0≤total gs:=by
  induction gs with
  |nil=>simp [total]
  |cons g gs ih=>exact add_nonneg (h g (by simp)) (ih (fun z hz=>h z (by simp [hz])))

lemma selected_nonneg {V:Type*}(gs:List (Group V))(h:∀g∈gs,0≤g.weight)(P:V→Prop):0≤selectedWeight gs P:=by
  induction gs with
  |nil=>simp [selectedWeight]
  |cons g gs ih=>
    change 0≤(if P g.vertex then g.weight else 0)+selectedWeight gs P
    exact add_nonneg (by split_ifs <;> [exact h g (by simp);norm_num]) (ih (fun z hz=>h z (by simp [hz])))

lemma selected_le_total {V:Type*}(gs:List (Group V))(h:∀g∈gs,0≤g.weight)(P:V→Prop):selectedWeight gs P≤total gs:=by
  induction gs with
  |nil=>simp [selectedWeight,total]
  |cons g gs ih=>
    change (if P g.vertex then g.weight else 0)+selectedWeight gs P≤g.weight+total gs
    exact add_le_add (by split_ifs <;> [exact le_rfl;exact h g (by simp)]) (ih (fun z hz=>h z (by simp [hz])))

lemma selected_partition {V:Type*}(gs:List (Group V))(P:V→Prop):selectedWeight gs P+selectedWeight gs (fun x=>¬P x)=total gs:=by
  induction gs with
  |nil=>simp [selectedWeight,total]
  |cons g gs ih=>
    simp only [selectedWeight,total,List.map_cons,List.sum_cons] at *
    by_cases h:P g.vertex <;> simp only [h,if_true,if_false,not_true_eq_false,not_false_eq_true,zero_add] <;> linarith

lemma expect_recipient_aux {V:Type*}(gs:List (Group V))(d:ℝ)(f:V→ℝ):
    expect (gs.map fun g=>(g.vertex,g.weight/d)) f=(gs.map fun g=>g.weight*f g.vertex).sum/d:=by
  induction gs with
  |nil=>simp [expect]
  |cons g gs ih=>
    change g.weight/d*f g.vertex+expect (gs.map fun g=>(g.vertex,g.weight/d)) f=(g.weight*f g.vertex+(gs.map fun g=>g.weight*f g.vertex).sum)/d
    rw [ih,add_div];ring

lemma recipient_good {V:Type*}(gs:List (Group V))(h:∀g∈gs,0≤g.weight)(ht:0<total gs):good (recipientLaw gs):=by
  constructor
  · intro z hz;obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hz;exact div_nonneg (h g hg) ht.le
  · unfold mass recipientLaw
    rw [expect_recipient_aux];simp only [mul_one];change total gs/total gs=1;exact div_self ht.ne'

lemma recipient_prob {V:Type*}(gs:List (Group V))(P:V→Prop):prob (recipientLaw gs) P=selectedWeight gs P/total gs:=by
  unfold prob recipientLaw
  rw [expect_recipient_aux];congr 1
  congr 1
  apply List.map_congr_left;intro g hg
  by_cases h:P g.vertex <;> simp [h]

/-- Actual draw law before assigning the (common) sample weight in SM2.3. -/
def groupDraw {V:Type*}(k:ℕ)(g:Group V)(tail:List (Group V)):Law (List V):=draws (recipientLaw tail) (copies k g)

lemma groupDraw_good {V:Type*}(k:ℕ)(g:Group V)(tail:List (Group V))
    (h:∀z∈tail,0≤z.weight)(ht:0<total tail):good (groupDraw k g tail):=
  draws_good _ (recipient_good tail h ht) _

lemma group_firstOnly {V:Type*}(k:ℕ)(g:Group V)(tail:List (Group V))(j:V)
    (h:∀z∈tail,0≤z.weight)(ht:0<total tail)(hc:0<copies k g):
    prob (groupDraw k g tail) (firstOnly j)=(selectedWeight tail (fun x=>x=j)/total tail)*(1-selectedWeight tail (fun x=>x=j)/total tail)^(copies k g-1):=by
  unfold groupDraw
  have hn : copies k g = copies k g-1+1 := by omega
  conv_lhs => rw [hn]
  rw [firstOnly_probability _ (recipient_good tail h ht),recipient_prob]

lemma singleton_copy_prob {V:Type*}(k:ℕ)(g:Group V)(tail:List (Group V))(P:V→Prop)
    (h:∀z∈tail,0≤z.weight)(ht:0<total tail)(hc:copies k g=1):
    prob (groupDraw k g tail) (allP P)=selectedWeight tail P/total tail:=by
  unfold groupDraw;rw [hc,draws_all_prob _ (recipient_good tail h ht),pow_one,recipient_prob]

lemma group_no_bad_lower {V:Type*}(k:ℕ)(g:Group V)(tail:List (Group V))(P:V→Prop)
    (h:∀z∈tail,0≤z.weight)(ht:0<total tail)(wM:ℝ)(hwM:0≤wM)(hwM1:wM≤1)
    (hbad:selectedWeight tail (fun x=>¬P x)/total tail≤wM):
    1-(copies k g:ℝ)*wM≤prob (groupDraw k g tail) (allP P):=by
  unfold groupDraw
  rw [draws_all_prob _ (recipient_good tail h ht)]
  have hgood:=prob_nonneg _ (recipient_good tail h ht) P
  have hc:=prob_compl _ (recipient_good tail h ht) P
  rw [recipient_prob tail (fun x=>¬P x)] at hc
  have hl:1-wM≤prob (recipientLaw tail) P:=by linarith
  exact (bernoulli wM hwM hwM1 _).trans (pow_le_pow_left₀ (by linarith) hl _)

/-- Exact weighted edges emitted by one group, all share the prescribed
SM2.3 weight. Tail is fixed because newly sampled edges never touch v. -/
structure Fill (V:Type*) where
  src:V
  dst:V
  weight:ℝ

def emit {V:Type*}(k:ℕ)(d:ℝ)(g:Group V)(tail:List (Group V))(ys:List V):List (Fill V):=
  ys.map (fun j=>⟨g.vertex,j,newWeight k d g tail⟩)

def starLaw {V:Type*}(k:ℕ)(d:ℝ):List (Group V)→Law (List (Fill V))
| []=>pureL []
| [_]=>pureL []
| g::h::tail=>bindL (groupDraw k g (h::tail)) (fun ys=>mapL (starLaw k d (h::tail)) (fun e=>emit k d g (h::tail) ys++e))

/-- Source graph state retains only the two quantities inspected by SM2.3.
They determine its transition exactly, including aggregation of multiplicity. -/
structure Graph (V:Type*) where
  weight:V→V→ℝ
  count:V→V→ℕ

def grouped {V:Type*}(G:Graph V)(v:V)(neighbors:List V):List (Group V):=
  neighbors.map (fun i=>⟨i,G.weight v i,G.count v i⟩)

def fillW {V:Type*}[DecidableEq V](es:List (Fill V))(i j:V):ℝ:=
  (es.map (fun e=>if (e.src=i ∧ e.dst=j) ∨ (e.src=j ∧ e.dst=i) then e.weight else 0)).sum

def fillC {V:Type*}[DecidableEq V](es:List (Fill V))(i j:V):ℕ:=
  (es.map (fun e=>if (e.src=i ∧ e.dst=j) ∨ (e.src=j ∧ e.dst=i) then 1 else 0)).sum

def updated {V:Type*}[DecidableEq V](G:Graph V)(v:V)(es:List (Fill V)):Graph V:=
  ⟨fun i j=>if i=v ∨ j=v then 0 else G.weight i j+fillW es i j,
   fun i j=>if i=v ∨ j=v then 0 else G.count i j+fillC es i j⟩

def pivotLaw {V:Type*}[DecidableEq V](k:ℕ)(G:Graph V)(v:V)(neighbors:List V):Law (Graph V):=
  mapL (starLaw k (total (grouped G v neighbors)) (grouped G v neighbors)) (updated G v)

lemma update_away {V:Type*}[DecidableEq V](G:Graph V)(v i j:V)(es:List (Fill V))(hi:i≠v)(hj:j≠v):
    (updated G v es).weight i j=G.weight i j+fillW es i j ∧ (updated G v es).count i j=G.count i j+fillC es i j:=by simp [updated,hi,hj]

lemma map_const_sum {A:Type*}(l:List A)(w:ℝ):(l.map (fun _=>w)).sum=(l.length:ℝ)*w:=by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih];ring

lemma emit_total {V:Type*}(k:ℕ)(d:ℝ)(g:Group V)(tail:List (Group V))(ys:List V)
    (hy:ys.length=copies k g)(hc:0<copies k g):
    ((emit k d g tail ys).map Fill.weight).sum=g.weight*total tail/d:=by
  simp only [emit,List.map_map,Function.comp_def,map_const_sum,hy,newWeight]
  have hc':(copies k g:ℝ)≠0:=by exact_mod_cast hc.ne'
  field_simp

lemma group_total_lower {V:Type*}(k:ℕ)(d W M:ℝ)(g:Group V)(tail:List (Group V))(ys:List V)
    (hy:ys.length=copies k g)(hc:0<copies k g)(hw:0≤g.weight)
    (hW:0≤W)(hM:0<M)(hd:M≤d)(ht:d-W≤total tail):
    g.weight*(1-W/M)≤((emit k d g tail ys).map Fill.weight).sum ∧
    (total tail≤d→((emit k d g tail ys).map Fill.weight).sum≤g.weight):=by
  rw [emit_total k d g tail ys hy hc]
  have hd0:0<d:=lt_of_lt_of_le hM hd
  constructor
  · have hh:1-W/M≤total tail/d:=by
      calc
        _≤1-W/d:=sub_le_sub_left (div_le_div_of_nonneg_left hW hM hd) 1
        _=(d-W)/d:=by field_simp
        _≤_:=div_le_div_of_nonneg_right ht hd0.le
    rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left hh hw
  · intro hh;rw [mul_div_assoc];exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd0).2 (by simpa using hh)) hw).trans_eq (mul_one _)

#print axioms recipient_good
#print axioms group_firstOnly
#print axioms group_no_bad_lower
#print axioms emit_total
#print axioms group_total_lower
end
end ACSK
