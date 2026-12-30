import ACSKSource
namespace ACSK
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The recorded star has the same independent recipient groups as SM2.3,
retaining lists of recipients instead of combining their emitted edges. -/
def starRecord {V:Type*}(k:ℕ):List (Group V)→Law (List (Group V×List V))
| []=>pureL []
| [g]=>pureL [(g,[])]
| g::h::tail=>bindL (groupDraw k g (h::tail)) (fun ys=>mapL (starRecord k (h::tail)) (List.cons (g,ys)))

theorem starRecord_good {V:Type*}(k:ℕ)(gs:List (Group V))(h:∀g∈gs,0<g.weight):good (starRecord k gs):=by
  induction gs with
  |nil=>exact good_pure _
  |cons g gs ih=>
    cases gs with
    |nil=>exact good_pure _
    |cons j js=>
      have ht:0<total (j::js):=by
        change 0<j.weight+total js
        exact add_pos_of_pos_of_nonneg (h j (by simp)) (total_nonneg js (fun z hz=>(h z (by simp [hz])).le))
      have hg:=groupDraw_good k g (j::js) (fun z hz=>(h z (by simp [hz])).le) ht
      exact good_bind _ hg _ (fun z _=>good_map _ (ih (fun a ha=>h a (by simp [ha]))) _)

def markedCount {V:Type*}(M:Group V→Prop):List (Group V)→ℕ
| []=>0
| g::gs=>(if M g then 1 else 0)+markedCount M gs

def recordsGood {V:Type*}(M:Group V→Prop)(P:Group V→List V→Prop)(zs:List (Group V×List V)):Prop:=
  ∀ z∈zs, M z.1→P z.1 z.2

def localBounds {V:Type*}(k:ℕ)(M:Group V→Prop)(P:Group V→List V→Prop)(p:ℝ):List (Group V)→Prop
| []=>True
| [g]=>¬M g
| g::h::tail=>(M g→p≤prob (groupDraw k g (h::tail)) (P g)) ∧ localBounds k M P p (h::tail)

/-- Product bound for the actual ordered star groups. Unmarked groups are unrestricted. -/
theorem marked_star_probability {V:Type*}(k:ℕ)(gs:List (Group V))(h:∀g∈gs,0<g.weight)
    (M:Group V→Prop)(P:Group V→List V→Prop)(p:ℝ)(hp:0≤p)(hlocal:localBounds k M P p gs):
    p^(markedCount M gs)≤prob (starRecord k gs) (recordsGood M P):=by
  induction gs with
  |nil=>rw [starRecord,prob_pure];simp [markedCount,recordsGood]
  |cons g gs ih=>
    cases gs with
    |nil=>
      have hu:¬M g:=hlocal
      rw [starRecord,prob_pure];simp [markedCount,recordsGood,hu]
    |cons j js=>
      have hh:=hlocal.1
      have hi:=ih (fun a ha=>h a (by simp [ha])) hlocal.2
      have ht:0<total (j::js):=by change 0<j.weight+total js;exact add_pos_of_pos_of_nonneg (h j (by simp)) (total_nonneg js (fun z hz=>(h z (by simp [hz])).le))
      have hg:=groupDraw_good k g (j::js) (fun z hz=>(h z (by simp [hz])).le) ht
      let D:=groupDraw k g (j::js)
      let E:=starRecord k (j::js)
      rw [starRecord,prob_bind]
      change p^((if M g then 1 else 0)+markedCount M (j::js))≤expect D (fun ys=>prob (mapL E (List.cons (g,ys))) (recordsGood M P))
      have he:(fun ys=>prob (mapL E (List.cons (g,ys))) (recordsGood M P))=fun ys=>@ite ℝ (M g→P g ys) (Classical.propDecidable _) (prob E (recordsGood M P)) 0:=by
        funext ys;rw [prob_map]
        have hrec:(fun zs=>recordsGood M P ((g,ys)::zs))=fun zs=>(M g→P g ys)∧recordsGood M P zs:=by
          funext zs;apply propext; simp [recordsGood]
        rw [hrec]
        by_cases hy:M g→P g ys
        · rw [if_pos hy];congr 1;funext z;apply propext; exact ⟨fun h=>h.2,fun h=>⟨hy,h⟩⟩
        · rw [if_neg hy];unfold prob;simp [hy,expect]
      rw [he,expect_indicator_scale D (fun ys=>M g→P g ys)]
      by_cases hm:M g
      · simp only [hm,if_true,true_implies,pow_add,pow_one]
        have h1:p≤prob D (P g):=hh hm
        have h2:0≤prob E (recordsGood M P):=prob_nonneg _ (starRecord_good k _ (fun a ha=>h a (by simp [ha]))) _
        rw [mul_comm (prob E _) _]
        exact mul_le_mul h1 hi (pow_nonneg hp _) (prob_nonneg D hg _)
      · simp only [hm,if_false,zero_add,false_implies]
        have he':prob D (fun _=>True)=1:=by unfold prob; simp only [if_true];exact hg.2
        rw [he',mul_one];exact hi

/-- Explicit exceptional and nonexceptional recipient labels. Ties in the
weight-two tail can be ordered arbitrarily: the exceptional group law is unchanged. -/
abbrev UVertex:=Nat⊕Option Nat
def uV:UVertex:=Sum.inr none
def uGroup (k l:ℕ):Group UVertex:=⟨Sum.inl l,1,k⟩
def vGroup (k:ℕ):Group UVertex:=⟨uV,2,k⟩
def wGroups (k:ℕ):List (Group UVertex):=(List.range k).map (fun j=>⟨Sum.inr (some j),2,k⟩)
def uGroups (k:ℕ):ℕ→ℕ→List (Group UVertex)
| 0,_=>vGroup k::wGroups k
| r+1,l=>uGroup k l::uGroups k r (l+1)

def UMarked (g:Group UVertex):Prop:=∃l,g.vertex=Sum.inl l

theorem w_total (k:ℕ):total (wGroups k)=2*(k:ℝ):=by simp [total,wGroups,List.map_map,Function.comp_def,map_const_sum,nsmul_eq_mul,mul_comm]
theorem w_to_v (k:ℕ):selectedWeight (wGroups k) (fun x=>x=uV)=0:=by simp [selectedWeight,wGroups,List.map_map,Function.comp_def,uV]

theorem u_total (k q l:ℕ):total (uGroups k q l)=(q:ℝ)+2*(k+1:ℝ):=by
  induction q generalizing l with
  |zero=>change 2+total (wGroups k)=_;rw [w_total];push_cast;ring
  |succ q ih=>change 1+total (uGroups k q (l+1))=_;rw [ih];push_cast;ring

theorem u_to_v (k q l:ℕ):selectedWeight (uGroups k q l) (fun x=>x=uV)=2:=by
  induction q generalizing l with
  |zero=>simp only [uGroups,selectedWeight,List.map_cons,List.sum_cons,vGroup,if_pos rfl];have h:=w_to_v k;unfold selectedWeight at h;rw [h];norm_num
  |succ q ih=>simp only [uGroups,selectedWeight,List.map_cons,List.sum_cons,uGroup];have h:=ih (l+1);unfold selectedWeight at h;rw [h];simp [uV]

theorem u_pos (k q l:ℕ):∀g∈uGroups k q l,0<g.weight:=by
  induction q generalizing l with
  |zero=>intro g hg;simp [uGroups,wGroups,vGroup] at hg;rcases hg with rfl|⟨j,hj,rfl⟩ <;> norm_num
  |succ q ih=>intro g hg;change g∈uGroup k l::uGroups k q (l+1) at hg;rw [List.mem_cons] at hg;rcases hg with rfl|h;norm_num [uGroup];exact ih _ _ h

theorem u_count (k q l:ℕ):markedCount UMarked (uGroups k q l)=q:=by
  have hW:markedCount UMarked (wGroups k)=0:=by
    unfold wGroups
    generalize List.range k=ls
    induction ls with
    |nil=>rfl
    |cons a ls ih=>simp [markedCount,UMarked,ih]
  induction q generalizing l with
  |zero=>change (if UMarked (vGroup k) then 1 else 0)+markedCount UMarked (wGroups k)=0;rw [hW];simp [UMarked,vGroup,uV]
  |succ q ih=>change (if UMarked (uGroup k l) then 1 else 0)+markedCount UMarked (uGroups k q (l+1))=q+1;rw [ih];simp [UMarked,uGroup,Nat.add_comm]

theorem u_local (k q l:ℕ)(hk:2≤k)(hq:q≤k):
    localBounds k UMarked (fun _=>firstOnly uV) (1/(2*(k:ℝ)^2)) (uGroups k q l):=by
  induction q generalizing l with
  |zero=>
    have hW:(∀g∈wGroups k,¬UMarked g):=by intro g hg;simp [wGroups] at hg;obtain ⟨j,hj,rfl⟩:=hg;simp [UMarked]
    have hgn:¬UMarked (vGroup k):=by simp [UMarked,vGroup,uV]
    have hall:(∀g∈vGroup k::wGroups k,¬UMarked g):=by intro g hg;rw [List.mem_cons] at hg;rcases hg with rfl|h;exact hgn;exact hW _ h
    change localBounds k UMarked (fun _=>firstOnly uV) (1/(2*(k:ℝ)^2)) (vGroup k::wGroups k)
    generalize vGroup k::wGroups k=ls at hall ⊢
    induction ls with
    |nil=>trivial
    |cons g gs ih=>cases gs with
      |nil=>exact hall g (by simp)
      |cons j js=>exact ⟨fun h=>False.elim (hall g (by simp) h),ih (fun a ha=>hall a (by simp [ha]))⟩
  |succ q ih=>
    have htail:uGroups k q (l+1)≠[]:=by cases q <;> simp [uGroups]
    let tail:=uGroups k q (l+1)
    have ht:0<total tail:=by dsimp [tail];rw [u_total];positivity
    have hp:∀ z∈tail,0≤z.weight:=fun z hz=>(u_pos k q (l+1) z hz).le
    have hcopies:copies k (uGroup k l)=k:=by simp [copies,uGroup]
    have hq':(q:ℝ)≤k:=by exact_mod_cast (show q≤k by omega)
    have h2:(2:ℝ)≤k:=by exact_mod_cast hk
    have hpl:1/(2*(k:ℝ))≤selectedWeight tail (fun x=>x=uV)/total tail:=by
      dsimp [tail];rw [u_to_v,u_total];apply (div_le_div_iff₀ (by positivity) (by positivity)).2;linarith
    have hpu:selectedWeight tail (fun x=>x=uV)/total tail≤1/(k:ℝ):=by
      dsimp [tail];rw [u_to_v,u_total];apply (div_le_div_iff₀ (by positivity) (by positivity)).2;linarith [Nat.cast_nonneg (α:=ℝ) q]
    have hbound:1/(2*(k:ℝ)^2)≤prob (groupDraw k (uGroup k l) tail) (firstOnly uV):=by
      rw [group_firstOnly k _ tail uV hp ht (by rw [hcopies];omega),hcopies]
      exact firstOnly_lower k hk _ hpl hpu
    change localBounds k UMarked (fun _=>firstOnly uV) (1/(2*(k:ℝ)^2)) (uGroup k l::tail)
    cases hcase:tail with
    |nil=>exact (htail hcase).elim
    |cons h t=>
      change (UMarked (uGroup k l)→_≤prob (groupDraw k (uGroup k l) (h::t)) (firstOnly uV)) ∧ localBounds k UMarked (fun _=>firstOnly uV) _ (h::t)
      rw [←hcase];exact ⟨fun _=>hbound,ih (l+1) (by omega)⟩

theorem u_prefix_probability (k q:ℕ)(hk:2≤k)(hq:q≤k):
    (1/(2*(k:ℝ)^2))^q≤prob (starRecord k (uGroups k q 0)) (recordsGood UMarked (fun _=>firstOnly uV)):=by
  have h:=marked_star_probability k (uGroups k q 0) (u_pos k q 0) UMarked (fun _=>firstOnly uV) (1/(2*(k:ℝ)^2)) (by positivity) (u_local k q 0 hk hq)
  rwa [u_count] at h

#print axioms marked_star_probability
#print axioms u_prefix_probability
end
end ACSK
