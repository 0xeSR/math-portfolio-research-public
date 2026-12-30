import Std
namespace GilbertWidthCompletion
def One (u:V) : V→Prop:=fun x=>x=u
def Two (u v:V):V→Prop:=fun x=>x=u∨x=v
def Edge (u v:V):V→V→Prop:=fun a b=>(a=u∧b=v)∨(a=v∧b=u)
def Union (S T:V→Prop):V→Prop:=fun x=>S x∨T x
def EUnion (A B:V→V→Prop):V→V→Prop:=fun x y=>A x y∨B x y
def AddV (S:V→Prop)(z:V):V→Prop:=Union S (One z)
def AddE (A:V→V→Prop)(a b z:V):V→V→Prop:=EUnion A (EUnion (Edge a z) (Edge b z))
def SubE (A B:V→V→Prop):Prop:=∀x y,A x y→B x y
def DisE (A B:V→V→Prop):Prop:=∀x y,A x y→¬B x y
def Meet (S T U:V→Prop):Prop:=∀x,S x→T x→U x
inductive Net : (V→Prop)→(V→V→Prop)→V→V→Nat→Prop where
 |tip {u v:V}(ne:u≠v):Net (Two u v) (Edge u v) u v 1
 |par {S T A B u v n m}(l:Net S A u v n)(r:Net T B u v m)(meet:Meet S T (Two u v))(dis:DisE A B):
    Net (Union S T) (EUnion A B) u v (n+m)
 |ser {S T A B u v x n m}(l:Net S A u x n)(r:Net T B x v m)(meet:Meet S T (One x))(ne:u≠v)(dis:DisE A B):
    Net (Union S T) (EUnion A B) u v (n+m)
theorem ends {S:V→Prop}{A:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n):S u∧S v∧u≠v:=by
 induction h with
 |tip ne=>exact ⟨Or.inl rfl,Or.inr rfl,ne⟩
 |par l r hm hd il ir=>exact ⟨Or.inl il.1,Or.inl il.2.1,il.2.2⟩
 |ser l r hm ne hd il ir=>exact ⟨Or.inl il.1,Or.inr ir.2.1,ne⟩
theorem inside {S:V→Prop}{A:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n):
 ∀a b,A a b→S a∧S b∧a≠b:=by
 induction h with
 |tip ne=>
   intro a b e
   rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact ⟨Or.inl rfl,Or.inr rfl,ne⟩
   · exact ⟨Or.inr rfl,Or.inl rfl,Ne.symm ne⟩
 |par l r hm hd il ir|ser l r hm ne hd il ir=>
   intro a b e
   rcases e with h|h
   · have H:=il a b h;exact ⟨Or.inl H.1,Or.inl H.2.1,H.2.2⟩
   · have H:=ir a b h;exact ⟨Or.inr H.1,Or.inr H.2.1,H.2.2⟩
theorem incident {S:V→Prop}{A:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n):
 ∀a,S a→∃b,A a b:=by
 induction h with
 | @tip u v ne=>
   intro a ha
   rcases ha with rfl|rfl
   · exact ⟨v,Or.inl ⟨rfl,rfl⟩⟩
   · exact ⟨u,Or.inr ⟨rfl,rfl⟩⟩
 |par l r hm hd il ir|ser l r hm ne hd il ir=>
   intro a ha
   rcases ha with h|h
   · obtain ⟨b,hb⟩:=il a h;exact ⟨b,Or.inl hb⟩
   · obtain ⟨b,hb⟩:=ir a h;exact ⟨b,Or.inr hb⟩
theorem dis_symm {A B:V→V→Prop}(h:DisE A B):DisE B A:=fun x y hb ha=>h x y ha hb
theorem fresh_dis {S:V→Prop}{A B:V→V→Prop}{u v a b z:V}{n:Nat}(t:Net S B u v n)(h:DisE A B)(hz:¬S z):
 DisE (AddE A a b z) B:=by
 intro x y hE hB
 have H:=inside t x y hB
 rcases hE with hA|hA
 · exact h x y hA hB
 · rcases hA with hA|hA
   · rcases hA with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · exact hz H.2.1
     · exact hz H.1
   · rcases hA with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · exact hz H.2.1
     · exact hz H.1
theorem meet_add_left {S T U:V→Prop}{z:V}(h:Meet S T U)(hz:¬T z):Meet (AddV S z) T U:=by
 intro x hx ht
 rcases hx with hx|rfl
 · exact h x hx ht
 · exact False.elim (hz ht)
theorem meet_add_right {S T U:V→Prop}{z:V}(h:Meet S T U)(hz:¬S z):Meet S (AddV T z) U:=by
 intro x hx ht
 rcases ht with ht|rfl
 · exact h x hx ht
 · exact False.elim (hz hx)
theorem v_union_add_l (S T:V→Prop)(z:V):Union (AddV S z) T=AddV (Union S T) z:=by funext x;apply propext;simp only[Union,AddV,One];grind
theorem v_union_add_r (S T:V→Prop)(z:V):Union S (AddV T z)=AddV (Union S T) z:=by funext x;apply propext;simp only[Union,AddV,One];grind
theorem e_union_add_l (A B:V→V→Prop)(a b z:V):EUnion (AddE A a b z) B=AddE (EUnion A B) a b z:=by funext x y;apply propext;simp only[EUnion,AddE];grind
theorem e_union_add_r (A B:V→V→Prop)(a b z:V):EUnion A (AddE B a b z)=AddE (EUnion A B) a b z:=by funext x y;apply propext;simp only[EUnion,AddE];grind
theorem edge_swap (a b:V):Edge a b=Edge b a:=by funext x y;apply propext;unfold Edge;grind
theorem add_swap (A:V→V→Prop)(a b z:V):AddE A a b z=AddE A b a z:=by funext x y;apply propext;simp only[AddE,EUnion];grind
theorem sprout (a b z:V)(ne:a≠b)(az:a≠z)(bz:b≠z):
 Net (AddV (Two a b) z) (AddE (Edge a b) a b z) a b (1+2):=by
 have hm:Meet (Two a z) (Two z b) (One z):=by intro x hx hy;unfold Two One at *;grind
 have hd:DisE (Edge a z) (Edge z b):=by intro x y hx hy;unfold Edge at *;grind
 have hS:=Net.ser (Net.tip az) (Net.tip (Ne.symm bz)) hm ne hd
 have hm':Meet (Two a b) (Union (Two a z) (Two z b)) (Two a b):=fun x hx _=>hx
 have hd':DisE (Edge a b) (EUnion (Edge a z) (Edge z b)):=by intro x y hx hy;unfold Edge EUnion at *;grind
 have hN:=Net.par (Net.tip ne) hS hm' hd'
 have he:Union (Two a b) (Union (Two a z) (Two z b))=AddV (Two a b) z:=by funext x;apply propext;simp only[Union,Two,One,AddV];grind
 have he':EUnion (Edge a b) (EUnion (Edge a z) (Edge z b))=AddE (Edge a b) a b z:=by rw[edge_swap z b];rfl
 rw[he,he'] at hN
 exact hN
theorem expand {S:V→Prop}{A:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n):
 ∀a b z,A a b→¬S z→Net (AddV S z) (AddE A a b z) u v (n+2):=by
 induction h with
 | @tip x y ne=>
   intro a b z e fresh
   have xz:x≠z:=fun h=>fresh (Or.inl h.symm)
   have yz:y≠z:=fun h=>fresh (Or.inr h.symm)
   rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact sprout a b z ne xz yz
   · rw[add_swap]
     exact sprout b a z ne xz yz
 | @par S T A B u v n m l r meet dis il ir=>
   intro a b z e f
   have fS:¬S z:=fun hz=>f (Or.inl hz)
   have fT:¬T z:=fun hz=>f (Or.inr hz)
   rcases e with e|e
   · have H:=Net.par (il a b z e fS) r (meet_add_left meet fT) (fresh_dis r dis fT)
     rw[v_union_add_l,e_union_add_l] at H
     simpa only[Nat.add_right_comm n 2 m] using H
   · have H:=Net.par l (ir a b z e fT) (meet_add_right meet fS) (dis_symm (fresh_dis l (dis_symm dis) fS))
     rw[v_union_add_r,e_union_add_r] at H
     simpa only[Nat.add_assoc] using H
 | @ser S T A B u v x n m l r meet ne dis il ir=>
   intro a b z e f
   have fS:¬S z:=fun hz=>f (Or.inl hz)
   have fT:¬T z:=fun hz=>f (Or.inr hz)
   rcases e with e|e
   · have H:=Net.ser (il a b z e fS) r (meet_add_left meet fT) ne (fresh_dis r dis fT)
     rw[v_union_add_l,e_union_add_l] at H
     simpa only[Nat.add_right_comm n 2 m] using H
   · have H:=Net.ser l (ir a b z e fT) (meet_add_right meet fS) ne (dis_symm (fresh_dis l (dis_symm dis) fS))
     rw[v_union_add_r,e_union_add_r] at H
     simpa only[Nat.add_assoc] using H
inductive Elim : (V→Prop)→(V→V→Prop)→Nat→Prop where
 |base {u v:V}{A}(ne:u≠v)(sub:SubE A (Edge u v)):Elim (Two u v) A 2
 |step {S A B k z}(prior:Elim S A k)(fresh:¬S z)(N:List V)
    (sub:∀x,x∈N→S x)(small:N.length≤2)
    (fill:∀a∈N,∀b∈N,a≠b→A a b)
    (edges:∀x y,B x y→A x y∨∃a∈N,Edge a z x y):
    Elim (AddV S z) B (k+1)
theorem find_pair {S:V→Prop}{A:V→V→Prop}{u v:V}{n:Nat}(h:Net S A u v n)(N:List V)
 (sub:∀x,x∈N→S x)(small:N.length≤2)(fill:∀a∈N,∀b∈N,a≠b→A a b):
 ∃a b,A a b∧∀x,x∈N→Two a b x:=by
 cases N with
 |nil=>
   obtain ⟨b,hb⟩:=incident h u (ends h).1
   exact ⟨u,b,hb,by intro x hx;contradiction⟩
 |cons a L=>
   cases L with
   |nil=>
     obtain ⟨b,hb⟩:=incident h a (sub a (by simp))
     refine ⟨a,b,hb,?_⟩
     intro x hx;exact Or.inl (by simpa using hx)
   |cons b L=>
     cases L with
     |nil=>
       by_cases hab:a=b
       · subst b
         obtain ⟨b,hb⟩:=incident h a (sub a (by simp))
         refine ⟨a,b,hb,?_⟩
         intro x hx;exact Or.inl (by simpa using hx)
       · refine ⟨a,b,fill a (by simp) b (by simp) hab,?_⟩
         intro x hx;simpa[Two] using hx
     |cons c L=>simp at small
theorem completion {S:V→Prop}{A:V→V→Prop}{k:Nat}(h:Elim S A k):
 ∃B u v n,Net S B u v n∧SubE A B∧n+3=2*k:=by
 induction h with
 |base ne sub=>exact ⟨_,_,_,_,Net.tip ne,sub,by decide⟩
 |step prior fresh N sub small fill edges ih=>
   obtain ⟨B,u,v,n,t,inc,size⟩:=ih
   obtain ⟨a,b,e,cov⟩:=find_pair t N sub small (fun a ha b hb ne=>inc _ _ (fill a ha b hb ne))
   refine ⟨AddE B a b _,u,v,n+2,expand t a b _ e fresh,?_,by omega⟩
   intro x y hxy
   rcases edges x y hxy with ee|⟨c,hc,he⟩
   · exact Or.inl (inc _ _ ee)
   · rcases cov c hc with rfl|rfl
     · exact Or.inr (Or.inl he)
     · exact Or.inr (Or.inr he)
end GilbertWidthCompletion
#print axioms GilbertWidthCompletion.completion
