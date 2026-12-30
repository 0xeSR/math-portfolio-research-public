import Std
namespace VuDetWords
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
def words {X:Type}(cols:List X):Nat→List (List X)
 |0=>[[]]
 |n+1=>cols.flatMap (fun x=>(words cols n).map (fun w=>x::w))
theorem mem_words {X:Type}(cols:List X)(n:Nat)(w:List X):
 w∈words cols n↔w.length=n∧∀x,x∈w→x∈cols:=by
 induction n generalizing w with
 |zero=>cases w <;> simp[words]
 |succ n ih=>
   cases w with
   |nil=>simp[words]
   |cons x w=>
     constructor
     · intro h
       unfold words at h
       obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
       obtain ⟨v,hv,he⟩:=List.mem_map.mp h
       obtain ⟨rfl,rfl⟩:=List.cons.inj he
       obtain ⟨hL,hV⟩:=(ih v).mp hv
       refine ⟨by simp[hL],?_⟩
       intro y hy
       rw[List.mem_cons] at hy
       rcases hy with rfl|hy
       · exact ha
       · exact hV y hy
     · rintro ⟨hL,hV⟩
       unfold words
       refine List.mem_flatMap.mpr ⟨x,hV x List.mem_cons_self,?_⟩
       refine List.mem_map.mpr ⟨w,(ih w).mpr ⟨by simp only[List.length_cons] at hL;omega,?_⟩,rfl⟩
       intro y hy
       exact hV y (List.mem_cons_of_mem x hy)
theorem map_nodup_inj {X Y:Type}(f:X→Y)(hf:Function.Injective f)(xs:List X)(hn:xs.Nodup):
 (xs.map f).Nodup:=List.Pairwise.map f (fun _a _b h he=>h (hf he)) hn
theorem flat_nodup {X Y:Type}(xs:List X)(f:X→List Y)(hn:xs.Nodup)
 (hf:∀x,x∈xs→(f x).Nodup)
 (hd:∀x y,x∈xs→y∈xs→x≠y→∀z,z∈f x→z∉f y):
 (xs.flatMap f).Nodup:=by
 induction xs with
 |nil=>simp
 |cons x r ih=>
   rw[List.flatMap_cons,List.nodup_append]
   have h:=List.nodup_cons.mp hn
   refine ⟨hf x List.mem_cons_self,ih h.2 (fun y hy=>hf y (List.mem_cons_of_mem x hy))
       (fun a b ha hb he=>hd a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb) he),?_⟩
   intro a ha b hb he
   subst b
   obtain ⟨y,hy,hyb⟩:=List.mem_flatMap.mp hb
   exact (hd x y List.mem_cons_self (List.mem_cons_of_mem x hy) (fun hxy=>h.1 (hxy ▸ hy)) a ha) hyb
theorem words_nodup {X:Type}(cols:List X)(hc:cols.Nodup)(n:Nat):(words cols n).Nodup:=by
 induction n with
 |zero=>simp[words]
 |succ n ih=>
   unfold words
   apply flat_nodup _ _ hc
   · intro x _
     exact map_nodup_inj (fun w=>x::w) (fun _ _ h=>(List.cons.inj h).2) _ ih
   · intro x y _ _ h z hz hzy
     obtain ⟨w,_,he⟩:=List.mem_map.mp hz
     obtain ⟨r,_,hf⟩:=List.mem_map.mp hzy
     have hh:x::w=y::r:=he.trans hf.symm
     exact h (List.cons.inj hh).1
def swapAdj {X:Type}:Nat→List X→List X
 |0,x::y::xs=>y::x::xs
 |0,xs=>xs
 |k+1,x::xs=>x::swapAdj k xs
 |_k+1,[]=>[]
theorem swap_perm {X:Type}(k:Nat)(xs:List X):(swapAdj k xs).Perm xs:=by
 induction k generalizing xs with
 |zero=>
   cases xs with
   |nil=>rfl
   |cons x xs=>
     cases xs with
     |nil=>rfl
     |cons y xs=>exact List.Perm.swap x y xs
 |succ k ih=>
   cases xs with
   |nil=>rfl
   |cons x xs=>exact List.Perm.cons x (ih xs)
theorem swap_involution {X:Type}(k:Nat)(xs:List X):swapAdj k (swapAdj k xs)=xs:=by
 induction k generalizing xs with
 |zero=>cases xs with |nil=>rfl |cons x xs=>cases xs <;> rfl
 |succ k ih=>cases xs with |nil=>rfl |cons x xs=>simp only[swapAdj,ih]
theorem swap_injective {X:Type}(k:Nat):Function.Injective (swapAdj (X:=X) k):=by
 intro xs ys h
 have he:=congrArg (swapAdj k) h
 rw[swap_involution,swap_involution] at he
 exact he
theorem swap_append {X:Type}(pre xs:List X):swapAdj pre.length (pre++xs)=pre++swapAdj 0 xs:=by
 induction pre with
 |nil=>rfl
 |cons x pre ih=>simp only[List.length_cons,List.cons_append,swapAdj,ih]
theorem swap_words_perm {X:Type}(cols:List X)(hc:cols.Nodup)(n k:Nat):
 ((words cols n).map (swapAdj k)).Perm (words cols n):=by
 apply (List.perm_ext_iff_of_nodup (map_nodup_inj _ (swap_injective k) _ (words_nodup cols hc n)) (words_nodup cols hc n)).mpr
 intro w
 constructor
 · intro hw
   obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hw
   have h:= (mem_words cols n v).mp hv
   have hP:=swap_perm k v
   exact (mem_words cols n _).mpr ⟨hP.length_eq.trans h.1,fun x hx=>h.2 x (hP.mem_iff.mp hx)⟩
 · intro hw
   refine List.mem_map.mpr ⟨swapAdj k w,?_,swap_involution k w⟩
   have h:=(mem_words cols n w).mp hw
   have hP:=swap_perm k w
   exact (mem_words cols n _).mpr ⟨hP.length_eq.trans h.1,fun x hx=>h.2 x (hP.mem_iff.mp hx)⟩
end VuDetWords
#print axioms VuDetWords.swap_words_perm

