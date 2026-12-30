import Std
namespace GilbertQ7Core
inductive Vx (N : Nat)
  | A (j : Fin N) | B (j : Fin N) | l (i : Nat) | r (i : Nat) | c (i : Nat)
open Vx

variable {N : Nat}

def Adj : Vx N → Vx N → Prop
  | A _, r i => i = 0
  | r i, A _ => i = 0
  | B _, l i => i = 0
  | l i, B _ => i = 0
  | l i, l j => i + 1 = j ∨ j + 1 = i
  | r i, r j => i + 1 = j ∨ j + 1 = i
  | l i, r j => i = 0 ∧ j = 0
  | r i, l j => i = 0 ∧ j = 0
  | l i, c j => i = j + 1
  | c j, l i => i = j + 1
  | r i, c j => i = j + 1
  | c j, r i => i = j + 1
  | _, _ => False
abbrev Idx (N : Nat) := (Fin N ⊕ Fin N) ⊕ Bool

def pt : Idx N → Vx N
  | .inl (.inl j) => A j
  | .inl (.inr j) => B j
  | .inr false => l (N + 1)
  | .inr true => r (N + 1)

/-- Truncation-free `|a - b|`. -/
def ad (a b : Nat) : Nat := (a - b) + (b - a)

/-- Distances from the marked points. -/
def phi : Idx N → Vx N → Nat
  | .inl (.inl j), A k => if j = k then 0 else 2
  | .inl (.inl _), B _ => 3
  | .inl (.inl _), r i => i + 1
  | .inl (.inl _), l i => i + 2
  | .inl (.inl _), c i => i + 3
  | .inl (.inr j), B k => if j = k then 0 else 2
  | .inl (.inr _), A _ => 3
  | .inl (.inr _), l i => i + 1
  | .inl (.inr _), r i => i + 2
  | .inl (.inr _), c i => i + 3
  | .inr false, l i => ad (N + 1) i
  | .inr false, r i => if i = 0 then N + 2 else ad (N + 1) i + 2
  | .inr false, c i => ad (N + 1) (i + 1) + 1
  | .inr false, A _ => N + 3
  | .inr false, B _ => N + 2
  | .inr true, r i => ad (N + 1) i
  | .inr true, l i => if i = 0 then N + 2 else ad (N + 1) i + 2
  | .inr true, c i => ad (N + 1) (i + 1) + 1
  | .inr true, B _ => N + 3
  | .inr true, A _ => N + 2
theorem adj_symm {u v:Vx N} (h:Adj u v):Adj v u := by
  cases u <;> cases v <;> simp only [Adj] at * <;> omega
theorem phi_zero (m:Idx N):phi m (pt m)=0 := by
  rcases m with (j|j)|(_|_) <;> simp [pt,phi,ad]
theorem phi_zero_unique (m:Idx N) (v:Vx N) (hv:phi m v=0):v=pt m := by
  rcases m with (j | j) | (_ | _) <;> rcases v with k | k | k | k | k <;>
    simp only [pt, phi, ad] at * <;> first | omega | skip
  · split at hv
    · rename_i h; exact h.symm ▸ rfl
    · omega
  · split at hv
    · rename_i h; exact h.symm ▸ rfl
    · omega
  · congr 1; omega
  · split at hv <;> omega
  · split at hv <;> omega
  · congr 1; omega
theorem phi_lip (m:Idx N) (u v:Vx N) (h:Adj u v):phi m v≤phi m u+1 := by
  rcases m with (j | j) | (_ | _) <;> rcases u with a | a | a | a | a <;>
    rcases v with b | b | b | b | b <;> simp only [Adj, phi, ad] at * <;>
    first | omega | (split <;> omega) | (split <;> split <;> omega)
theorem phi_decrease (m:Idx N) (v:Vx N) (hv:phi m v≠0):∃u,Adj v u∧phi m u+1=phi m v := by
  rcases m with (j | j) | (_ | _)
  · rcases v with k | k | (_ | k) | (_ | k) | k
    · refine ⟨r 0, rfl, ?_⟩; simp only [phi] at *; split at * <;> simp_all
    · exact ⟨l 0, rfl, rfl⟩
    · exact ⟨r 0, ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨l k, Or.inr rfl, rfl⟩
    · exact ⟨A j, rfl, by simp [phi]⟩
    · exact ⟨r k, Or.inr rfl, rfl⟩
    · exact ⟨r (k + 1), rfl, rfl⟩
  · rcases v with k | k | (_ | k) | (_ | k) | k
    · exact ⟨r 0, rfl, rfl⟩
    · refine ⟨l 0, rfl, ?_⟩; simp only [phi] at *; split at * <;> simp_all
    · exact ⟨B j, rfl, by simp [phi]⟩
    · exact ⟨l k, Or.inr rfl, rfl⟩
    · exact ⟨l 0, ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨r k, Or.inr rfl, rfl⟩
    · exact ⟨l (k + 1), rfl, rfl⟩
  · rcases v with k | k | k | (_ | k) | k
    · exact ⟨r 0, rfl, by simp [phi]⟩
    · exact ⟨l 0, rfl, by simp [phi, ad]⟩
    · simp only [phi, ad] at hv
      by_cases h:k<N+1
      · exact ⟨l (k + 1), Or.inl rfl, by simp only [phi, ad]; omega⟩
      · exact ⟨l (k - 1), Or.inr (by omega), by simp only [phi, ad]; omega⟩
    · exact ⟨l 0, ⟨rfl, rfl⟩, by simp [phi, ad]⟩
    · exact ⟨c k, rfl, by simp [phi]⟩
    · exact ⟨l (k + 1), rfl, by simp [phi]⟩
  · rcases v with k | k | (_ | k) | k | k
    · exact ⟨r 0, rfl, by simp [phi, ad]⟩
    · exact ⟨l 0, rfl, by simp [phi]⟩
    · exact ⟨r 0, ⟨rfl, rfl⟩, by simp [phi, ad]⟩
    · exact ⟨c k, rfl, by simp [phi]⟩
    · simp only [phi, ad] at hv
      by_cases h:k<N+1
      · exact ⟨r (k + 1), Or.inl rfl, by simp only [phi, ad]; omega⟩
      · exact ⟨r (k - 1), Or.inr (by omega), by simp only [phi, ad]; omega⟩
    · exact ⟨r (k + 1), rfl, by simp [phi]⟩



inductive Walk {N:Nat} : Vx N→Vx N→Type
  | nil (u:Vx N):Walk u u
  | cons {u v w:Vx N}:Adj u v→Walk v w→Walk u w
namespace Walk
def len : Walk u v→Nat
  | .nil _=>0
  | .cons _ p=>p.len+1
def support {u v:Vx N} : Walk u v→List (Vx N)
  | .nil u=>[u]
  | @cons _ u _ _ _ p=>u::p.support
def append (p:Walk u v) (q:Walk v w):Walk u w := match p with
  | .nil _=>q
  | .cons h p=>.cons h (p.append q)
theorem len_append (p:Walk u v) (q:Walk v w):(p.append q).len=p.len+q.len := by
  induction p with
  | nil=>simp [append,len]
  | cons h p ih=>simp [append,len,ih];omega
def reverse (p:Walk u v):Walk v u := match p with
  | .nil _=>.nil _
  | .cons h p=>p.reverse.append (.cons (adj_symm h) (.nil _))
theorem len_reverse (p:Walk u v):p.reverse.len=p.len := by
  induction p with
  | nil=>rfl
  | cons h p ih=>simp [reverse,len_append,ih,len]
theorem begin_mem (p:Walk u v):u∈p.support := by cases p <;> simp [support]
theorem end_mem (p:Walk u v):v∈p.support := by
  induction p with
  | nil=>simp [support]
  | cons h p ih=>exact List.mem_cons_of_mem _ ih
theorem split_mem (p:Walk u v) (x:Vx N) (hx:x∈p.support):
    ∃ a:Walk u x,∃ b:Walk x v,a.len+b.len=p.len := by
  induction p with
  | nil u=>
    have he:x=u:=by simpa [support] using hx
    subst x
    exact ⟨.nil _,.nil _,rfl⟩
  | @cons u z v h p ih=>
    change x∈u::p.support at hx
    rcases List.mem_cons.mp hx with he|he
    · subst x;exact ⟨.nil _,.cons h p,by simp [len]⟩
    · obtain ⟨a,b,hh⟩:=ih he
      exact ⟨.cons h a,b,by simp [len];omega⟩
theorem exists_pos (p:Walk u v) (n:Nat) (h:n≤p.len):
    ∃x∈p.support,∃a:Walk u x,∃b:Walk x v,a.len=n∧a.len+b.len=p.len := by
  induction p generalizing n with
  | nil u=>
    have hn:n=0:=by simpa [len] using h
    subst n
    exact ⟨u,by simp [support],.nil _,.nil _,rfl,rfl⟩
  | @cons u z v h₁ p ih=>
    cases n with
    | zero=>exact ⟨u,begin_mem _,.nil _,.cons h₁ p,rfl,by simp [len]⟩
    | succ n=>
      have hh:n≤p.len:=by simpa [len] using h
      obtain ⟨x,hx,a,b,ha,hab⟩:=ih n hh
      exact ⟨x,List.mem_cons_of_mem _ hx,.cons h₁ a,b,by simp [len,ha],by simp [len];omega⟩
end Walk
theorem potential_low (m:Idx N) (p:Walk u v):phi m v≤phi m u+p.len := by
  induction p with
  | nil=>simp [Walk.len]
  | @cons u z v h p ih=>have hl:=phi_lip m u z h;simp only [Walk.len];omega
theorem potential_path (m:Idx N) (v:Vx N):∃ p:Walk v (pt m),p.len=phi m v := by
  have h:∀n:Nat,∀v:Vx N,phi m v=n→∃p:Walk v (pt m),p.len=n := by
    intro n
    induction n with
    | zero=>intro v hv;have hh:=phi_zero_unique m v hv;subst v;exact ⟨.nil _,rfl⟩
    | succ n ih=>
      intro v hv
      obtain ⟨u,hu,hl⟩:=phi_decrease m v (by omega)
      obtain ⟨p,hp⟩:=ih u (by omega)
      exact ⟨.cons hu p,by simp [Walk.len,hp]⟩
  exact h _ _ rfl
theorem exact_marked_dist (m:Idx N) (v:Vx N):
    (∃p:Walk (pt m) v,p.len=phi m v)∧∀p:Walk (pt m) v,phi m v≤p.len := by
  obtain ⟨p,hp⟩:=potential_path m v
  refine ⟨⟨p.reverse,by rw [Walk.len_reverse,hp]⟩,?_⟩
  intro p
  have hh:=potential_low m p
  rw [phi_zero] at hh
  omega
def dm (i j:Idx N):Nat:=phi i (pt j)
theorem dm_symm (i j:Idx N):dm i j=dm j i := by
  obtain ⟨p,hp⟩:=(exact_marked_dist i (pt j)).1
  obtain ⟨q,hq⟩:=(exact_marked_dist j (pt i)).1
  have h₁:=(exact_marked_dist i (pt j)).2 q.reverse
  have h₂:=(exact_marked_dist j (pt i)).2 p.reverse
  rw [Walk.len_reverse,hq] at h₁
  rw [Walk.len_reverse,hp] at h₂
  exact Nat.le_antisymm h₁ h₂
def Btw (i j:Idx N) (v:Vx N):Prop:=phi i v+phi j v=dm i j
theorem btw_of_mem {i j:Idx N} (p:Walk (pt i) (pt j)) (hp:p.len=dm i j) (v:Vx N) (hv:v∈p.support):
    Btw i j v := by
  obtain ⟨a,b,hab⟩:=p.split_mem v hv
  have ha:=(exact_marked_dist i v).2 a
  have hb:=(exact_marked_dist j v).2 b.reverse
  rw [Walk.len_reverse] at hb
  obtain ⟨q,hq⟩:=(exact_marked_dist i v).1
  obtain ⟨r,hr⟩:=potential_path j v
  have hh:=(exact_marked_dist i (pt j)).2 (q.append r)
  rw [Walk.len_append,hq,hr] at hh
  unfold Btw dm at *
  omega

set_option maxHeartbeats 0 in
theorem btw_inj {i j:Idx N} {u v:Vx N} (hu:Btw i j u) (hv:Btw i j v) (h:phi i u=phi i v):u=v := by
  unfold Btw dm at *
  rcases i with (i|i)|(_|_) <;> rcases j with (j|j)|(_|_) <;>
    rcases u with a|a|a|a|a <;> rcases v with b|b|b|b|b <;>
    simp only [phi,pt,ad] at *
  all_goals first | omega | (congr 1;omega) | grind
theorem mem_of_btw {i j:Idx N} (p:Walk (pt i) (pt j)) (hp:p.len=dm i j) (v:Vx N) (hv:Btw i j v):
    v∈p.support := by
  have hle:phi i v≤p.len:=by unfold Btw at hv;omega
  obtain ⟨x,hx,a,b,ha,hab⟩:=p.exists_pos (phi i v) hle
  have hxbt:=btw_of_mem p hp x hx
  have h₁:=(exact_marked_dist i x).2 a
  have h₂:=(exact_marked_dist j x).2 b.reverse
  rw [Walk.len_reverse] at h₂
  have he:phi i x=phi i v:=by unfold Btw at hxbt;omega
  have hh:=btw_inj hxbt hv he
  exact hh ▸ hx
def sb : Idx N→Idx N→Idx N→Nat
  | .inl _,.inr a,.inr b=>if a=b then 0 else 2
  | .inr a,.inl _,.inr b=>if a=b then 0 else 2
  | .inr a,.inr b,.inl _=>if a=b then 0 else 2
  | _,_,_=>0
theorem sb_rot (i j k:Idx N):sb j k i=sb i j k := by
  rcases i with (i|i)|(_|_) <;> rcases j with (j|j)|(_|_) <;> rcases k with (k|k)|(_|_) <;> simp [sb]
theorem rung_path (i:Nat):∃p:Walk (l (N:=N) i) (r i),p.len≤2 := by
  cases i with
  | zero=>exact ⟨.cons (v:=r 0) (by exact ⟨rfl,rfl⟩) (.nil _),by simp [Walk.len]⟩
  | succ i=>exact ⟨.cons (v:=c i) rfl (.cons (v:=r (i+1)) rfl (.nil _)),by simp [Walk.len]⟩
set_option maxHeartbeats 0 in
theorem cover_core (i j k:Idx N) (v:Vx N) (hv:Btw i j v) (h0:¬(Btw j k v∨Btw k i v)):
    sb i j k=2 ∧ ((∃a,v=l a∧(Btw j k (r a)∨Btw k i (r a)))∨
      (∃a,v=r a∧(Btw j k (l a)∨Btw k i (l a)))∨
      (∃a,v=c a∧(Btw j k (l (a+1))∨Btw k i (l (a+1))))) := by
  unfold Btw dm at *
  rcases i with (i|i)|(_|_) <;> rcases j with (j|j)|(_|_) <;>
    rcases k with (k|k)|(_|_) <;> rcases v with a|a|a|a|a <;>
    simp only [phi,pt,ad,sb] at *
  all_goals first
    | (exfalso;omega)
    | (exfalso;grind)
    | (refine ⟨by first | rfl | simp,Or.inl ⟨a,rfl,?_⟩⟩;grind)
    | (refine ⟨by first | rfl | simp,Or.inr (Or.inl ⟨a,rfl,?_⟩)⟩;grind)
    | (refine ⟨by first | rfl | simp,Or.inr (Or.inr ⟨a,rfl,?_⟩)⟩;grind)
theorem cover (i j k:Idx N) (v:Vx N) (hv:Btw i j v):
    ∃u,(Btw j k u∨Btw k i u)∧∃p:Walk v u,p.len≤sb i j k := by
  by_cases h0:Btw j k v∨Btw k i v
  · exact ⟨v,h0,.nil _,by simp [Walk.len]⟩
  · obtain ⟨h2,⟨a,rfl,h⟩|⟨a,rfl,h⟩|⟨a,rfl,h⟩⟩:=cover_core i j k v hv h0
    · exact ⟨_,h,by rw [h2];exact rung_path a⟩
    · obtain ⟨p,hp⟩:=rung_path (N:=N) a
      exact ⟨_,h,p.reverse,by rw [h2,Walk.len_reverse];exact hp⟩
    · exact ⟨_,h,.cons (v:=l (a+1)) rfl (.nil _),by rw [h2];simp [Walk.len]⟩

def keep : Vx N→Prop
 | A _ | B _ =>True
 | l i | r i=>i≤N+1
 | c i=>i≤N
def fold : Vx N→Vx N
 | A j=>A j
 | B j=>B j
 | l i=>if i≤N+1 then l i else if i%2=N%2 then c N else l (N+1)
 | r i=>if i≤N+1 then r i else if i%2=N%2 then c N else l (N+1)
 | c i=>if i≤N then c i else if (i+1)%2=N%2 then l (N+1) else c N
theorem stays (x:Vx N):keep (fold x) := by
  cases x <;> simp only [fold] <;> (try split) <;> (try split) <;> simp only [keep] <;> omega
theorem fixed (x:Vx N) (hx:keep x):fold x=x := by cases x <;> simp [keep] at hx <;> simp [fold,hx]
set_option maxHeartbeats 0 in
theorem fold_adj {u v:Vx N} (h:Adj u v):Adj (fold u) (fold v) := by
  cases u <;> cases v <;> simp only [Adj] at h <;> try contradiction
  all_goals simp only [fold] <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp only [Adj] <;> omega
def adjFinite (u v:{x:Vx N//keep x}):Prop:=Adj u.val v.val
def mark (i:Idx N):{x:Vx N//keep x}:=⟨pt i,by rcases i with (i|i)|(_|_) <;> simp [pt,keep]⟩
theorem mark_inj (i j:Idx N) (h:mark i=mark j):i=j := by
  have hh:=congrArg Subtype.val h
  rcases i with (i|i)|(_|_) <;> rcases j with (j|j)|(_|_) <;> simp_all [mark,pt]
theorem btw_keep (i j:Idx N) (v:Vx N) (h:Btw i j v):keep v := by
  unfold Btw dm at h
  rcases i with (i|i)|(_|_) <;> rcases j with (j|j)|(_|_) <;> rcases v with a|a|a|a|a <;>
    simp only [phi,pt,ad,keep] at * <;> first | omega | grind
namespace Walk
def finiteFold (p:Walk u v):Walk (fold u) (fold v) := match p with
  | .nil _=>.nil _
  | .cons h p=>.cons (fold_adj h) p.finiteFold
theorem fold_len (p:Walk u v):p.finiteFold.len=p.len := by
  induction p with
  | nil=>rfl
  | cons h p ih=>simp [finiteFold,len,ih]
theorem fold_support (p:Walk u v):∀x∈p.finiteFold.support,keep x := by
  induction p with
  | nil u=>
    intro x hx
    have hh:x=fold u:=by simpa [finiteFold,support] using hx
    rw [hh]
    exact stays _
  | @cons u z v h p ih=>
    intro x hx
    change x∈fold u::p.finiteFold.support at hx
    rcases List.mem_cons.mp hx with hh|hh
    · rw [hh];exact stays _
    · exact ih x hh
def cast {u v u' v':Vx N} (hu:u=u') (hv:v=v') (p:Walk u v):Walk u' v' := hu ▸ hv ▸ p
theorem cast_len {u v u' v':Vx N} (hu:u=u') (hv:v=v') (p:Walk u v):(p.cast hu hv).len=p.len := by cases hu;cases hv;rfl
theorem cast_support {u v u' v':Vx N} (hu:u=u') (hv:v=v') (p:Walk u v):(p.cast hu hv).support=p.support := by cases hu;cases hv;rfl
end Walk
def FiniteWalk (u v:{x:Vx N//keep x}) := {p:Walk u.val v.val//∀x∈p.support,keep x}
theorem finite_connected (u v:{x:Vx N//keep x}):Nonempty (FiniteWalk u v) := by
  obtain ⟨p,hp⟩:=potential_path (.inr false) u.val
  obtain ⟨q,hq⟩:=potential_path (.inr false) v.val
  let path:Walk u.val v.val:=p.append q.reverse
  have hf:=path.fold_support
  have hu:=fixed u.val u.property
  have hv:=fixed v.val v.property
  let p':Walk u.val v.val:=path.finiteFold.cast hu hv
  refine ⟨⟨p',?_⟩⟩
  intro x hx
  change x∈(path.finiteFold.cast hu hv).support at hx
  rw [Walk.cast_support] at hx
  exact hf x hx
theorem finite_marked_exact (i j:Idx N):
    (∃p:FiniteWalk (mark i) (mark j),p.val.len=dm i j)∧∀p:FiniteWalk (mark i) (mark j),dm i j≤p.val.len := by
  obtain ⟨p,hp⟩:=(exact_marked_dist i (pt j)).1
  refine ⟨⟨⟨p,?_⟩,hp⟩,?_⟩
  · intro x hx
    exact btw_keep i j x (btw_of_mem p hp x hx)
  · intro p
    exact (exact_marked_dist i (pt j)).2 p.val
theorem finite_cover {i j k:Idx N} (p:FiniteWalk (mark i) (mark j)) (q:FiniteWalk (mark j) (mark k)) (s:FiniteWalk (mark k) (mark i))
    (hp:p.val.len=dm i j) (hq:q.val.len=dm j k) (hs:s.val.len=dm k i)
    (v:Vx N) (hv:v∈p.val.support):
    ∃u,(u∈q.val.support∨u∈s.val.support)∧∃w:Walk v u,w.len≤sb i j k∧∀x∈w.support,keep x := by
  obtain ⟨u,hu,w,hw⟩:=cover i j k v (btw_of_mem p.val hp v hv)
  have hmem:u∈q.val.support∨u∈s.val.support:=hu.imp (mem_of_btw q.val hq u) (mem_of_btw s.val hs u)
  have hkeep:keep u:=by rcases hmem with h|h;exact q.property u h;exact s.property u h
  have hvk:=p.property v hv
  have hf:=w.fold_support
  have hi:=fixed v hvk
  have hj:=fixed u hkeep
  let wp:Walk v u:=w.finiteFold.cast hi hj
  refine ⟨u,hmem,wp,?_,?_⟩
  · change (w.finiteFold.cast hi hj).len≤sb i j k
    rw [Walk.cast_len,Walk.fold_len];exact hw
  · intro x hx
    change x∈(w.finiteFold.cast hi hj).support at hx
    rw [Walk.cast_support] at hx
    exact hf x hx

def vertices (N:Nat):List (Vx N):=
  (List.finRange N).map A ++ (List.finRange N).map B ++
  (List.range (N+2)).map l ++ (List.range (N+2)).map r ++ (List.range (N+1)).map c
theorem vertices_complete (v:Vx N):v∈vertices N↔keep v := by
  cases v <;> simp [vertices,keep,List.mem_map,List.mem_range] <;> omega
theorem vertices_card (N:Nat):(vertices N).length=5*N+5 := by
  simp [vertices]
  omega
def markedList (N:Nat):List (Idx N):=
  (List.finRange N).map (fun i=>Sum.inl (Sum.inl i)) ++
  (List.finRange N).map (fun i=>Sum.inl (Sum.inr i)) ++ [.inr false,.inr true]
theorem marked_card (N:Nat):(markedList N).length=2*N+2 := by
  simp [markedList];omega
theorem marked_complete (i:Idx N):i∈markedList N := by
  rcases i with (i|i)|(_|_) <;> simp [markedList]
theorem marked_nodup (N:Nat):(markedList N).Nodup := by
  unfold markedList
  simp only [List.nodup_append]
  have h1:((List.finRange N).map (fun i=> (Sum.inl (Sum.inl i):Idx N))).Nodup := by
    apply List.Pairwise.map _ _ (List.nodup_finRange N)
    intro a b h he
    exact h (by simp_all)
  have h2:((List.finRange N).map (fun i=> (Sum.inl (Sum.inr i):Idx N))).Nodup := by
    apply List.Pairwise.map _ _ (List.nodup_finRange N)
    intro a b h he
    exact h (by simp_all)
  refine ⟨⟨h1,h2,?_⟩,by simp,?_⟩
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
    simp
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha|ha <;>
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha <;>
      simp at hb <;> rcases hb with rfl|rfl <;> simp
structure Triangle (i j k:Idx N) where
  p:FiniteWalk (mark i) (mark j)
  q:FiniteWalk (mark j) (mark k)
  s:FiniteWalk (mark k) (mark i)
  hp:p.val.len=dm i j
  hq:q.val.len=dm j k
  hs:s.val.len=dm k i
theorem triangle_exists (i j k:Idx N):Nonempty (Triangle i j k) := by
  obtain ⟨p,hp⟩:=(finite_marked_exact i j).1
  obtain ⟨q,hq⟩:=(finite_marked_exact j k).1
  obtain ⟨s,hs⟩:=(finite_marked_exact k i).1
  exact ⟨⟨p,q,s,hp,hq,hs⟩⟩
def Near {i j k:Idx N} (p:FiniteWalk (mark i) (mark j)) (q:FiniteWalk (mark j) (mark k)) (s:FiniteWalk (mark k) (mark i)) (δ:Nat):Prop :=
  ∀ v∈p.val.support,∃u,(u∈q.val.support∨u∈s.val.support)∧∃w:Walk v u,w.len≤δ∧∀x∈w.support,keep x
def SlimLE {i j k:Idx N} (T:Triangle i j k) (δ:Nat):Prop :=
  Near T.p T.q T.s δ ∧ Near T.q T.s T.p δ ∧ Near T.s T.p T.q δ
theorem slim_le_sb {i j k:Idx N} (T:Triangle i j k):SlimLE T (sb i j k) := by
  refine ⟨finite_cover T.p T.q T.s T.hp T.hq T.hs,?_,?_⟩
  · rw [←sb_rot i j k]
    exact finite_cover T.q T.s T.p T.hq T.hs T.hp
  · rw [sb_rot k i j]
    exact finite_cover T.s T.p T.q T.hs T.hp T.hq
theorem nat_minimum (P:Nat→Prop) (h:∃n,P n):∃n,P n∧∀m,P m→n≤m := by
  obtain ⟨n,hn⟩:=h
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases hlt:∃m,m<n∧P m
    · obtain ⟨m,hm,hp⟩:=hlt
      exact ih m hm hp
    · exact ⟨n,hn,by intro m hm;by_cases h:n≤m;exact h;exact False.elim (hlt ⟨m,by omega,hm⟩)⟩
noncomputable def slim {i j k:Idx N} (T:Triangle i j k):Nat:=
  Classical.choose (nat_minimum (SlimLE T) ⟨sb i j k,slim_le_sb T⟩)
theorem slim_minimal {i j k:Idx N} (T:Triangle i j k):
    SlimLE T (slim T) ∧ ∀δ,SlimLE T δ→slim T≤δ :=
  Classical.choose_spec (nat_minimum (SlimLE T) ⟨sb i j k,slim_le_sb T⟩)
theorem slim_bound {i j k:Idx N} (T:Triangle i j k):slim T≤sb i j k :=
  (slim_minimal T).2 _ (slim_le_sb T)
end GilbertQ7Core





#print axioms GilbertQ7Core.adj_symm
#print axioms GilbertQ7Core.phi_zero
#print axioms GilbertQ7Core.phi_zero_unique
#print axioms GilbertQ7Core.phi_lip
#print axioms GilbertQ7Core.phi_decrease
#print axioms GilbertQ7Core.Walk.len_append
#print axioms GilbertQ7Core.Walk.len_reverse
#print axioms GilbertQ7Core.Walk.begin_mem
#print axioms GilbertQ7Core.Walk.end_mem
#print axioms GilbertQ7Core.Walk.split_mem
#print axioms GilbertQ7Core.Walk.exists_pos
#print axioms GilbertQ7Core.potential_low
#print axioms GilbertQ7Core.potential_path
#print axioms GilbertQ7Core.exact_marked_dist
#print axioms GilbertQ7Core.dm_symm
#print axioms GilbertQ7Core.btw_of_mem
#print axioms GilbertQ7Core.btw_inj
#print axioms GilbertQ7Core.mem_of_btw
#print axioms GilbertQ7Core.sb_rot
#print axioms GilbertQ7Core.rung_path
#print axioms GilbertQ7Core.cover_core
#print axioms GilbertQ7Core.cover
#print axioms GilbertQ7Core.stays
#print axioms GilbertQ7Core.fixed
#print axioms GilbertQ7Core.fold_adj
#print axioms GilbertQ7Core.mark_inj
#print axioms GilbertQ7Core.btw_keep
#print axioms GilbertQ7Core.Walk.fold_len
#print axioms GilbertQ7Core.Walk.fold_support
#print axioms GilbertQ7Core.Walk.cast_len
#print axioms GilbertQ7Core.Walk.cast_support
#print axioms GilbertQ7Core.finite_connected
#print axioms GilbertQ7Core.finite_marked_exact
#print axioms GilbertQ7Core.finite_cover
#print axioms GilbertQ7Core.vertices_complete
#print axioms GilbertQ7Core.vertices_card
#print axioms GilbertQ7Core.marked_card
#print axioms GilbertQ7Core.marked_complete
#print axioms GilbertQ7Core.marked_nodup
#print axioms GilbertQ7Core.triangle_exists
#print axioms GilbertQ7Core.slim_le_sb
#print axioms GilbertQ7Core.nat_minimum
#print axioms GilbertQ7Core.slim_minimal
#print axioms GilbertQ7Core.slim_bound
