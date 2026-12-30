import ThermalLagrange
namespace ThermalCycle
open Lean.Grind ThermalLagrange
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableEq K]
theorem weight_perm (x:K){xs ys:List K}(h:xs.Perm ys):wgt x xs=wgt x ys:=by
 induction h with
 |nil=>rfl
 |cons a h ih=>simp only[wgt,ih]
 |swap a b r=>simp only[wgt];grind
 |trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem sum_perm {X:Type}(f:X→K){xs ys:List X}(h:xs.Perm ys):(xs.map f).sum=(ys.map f).sum:=by
 induction h with
 |nil=>rfl
 |cons a h ih=>simp only[List.map_cons,List.sum_cons,ih]
 |swap a b r=>simp only[List.map_cons,List.sum_cons];grind
 |trans h1 h2 ih1 ih2=>exact ih1.trans ih2
theorem list_sum_add {X:Type}(xs:List X)(f g:X→K):
 (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum:=by
 induction xs with
 |nil=>simp;grind
 |cons a r ih=>simp only[List.map_cons,List.sum_cons,ih];grind
def walkF {V A:Type}(move:A→V→V):List A→V→V
 |[],s=>s
 |j::r,s=>walkF move r (move j s)
def vertices {V A:Type}(move:A→V→V):List A→V→List V
 |[],_=>[]
 |j::r,s=>s::vertices move r (move j s)
def rot {V A:Type}(move:A→V→V)(p:V×List A):V×List A:=
 match p.2 with
 |[]=>p
 |j::r=>(move j p.1,r++[j])
def term {V A:Type}(move:A→V→V)(E:V→K)(p:V×List A):K:=
 wgt (E p.1) ((vertices move p.2 p.1).map E)
def rotTerms {V A:Type}(move:A→V→V)(E:V→K):Nat→(V×List A)→List K
 |0,_=>[]
 |n+1,p=>term move E p :: rotTerms move E n (rot move p)
theorem walk_append {V A:Type}(move:A→V→V)(l r:List A)(s:V):
 walkF move (l++r) s=walkF move r (walkF move l s):=by
 induction l generalizing s with
 |nil=>rfl
 |cons j l ih=>exact ih (move j s)
theorem vertices_append {V A:Type}(move:A→V→V)(l r:List A)(s:V):
 vertices move (l++r) s=vertices move l s++vertices move r (walkF move l s):=by
 induction l generalizing s with
 |nil=>rfl
 |cons j l ih=>simp only[List.cons_append,vertices,walkF,ih]
theorem path_length {V A:Type}(move:A→V→V)(w:List A)(s:V):
 (vertices move w s).length=w.length:=by
 induction w generalizing s with
 |nil=>rfl
 |cons j r ih=>simp only[vertices,List.length_cons,ih]
theorem rotated_closed {V A:Type}(move:A→V→V)(j:A)(r:List A)(s:V)
 (h:walkF move (j::r) s=s):walkF move (r++[j]) (move j s)=move j s:=by
 rw[walk_append]
 change walkF move [j] (walkF move (j::r) s)=move j s
 rw[h]
 rfl
theorem rotated_path_perm {V A:Type}(move:A→V→V)(j:A)(r:List A)(s:V)
 (h:walkF move (j::r) s=s):
 (vertices move (r++[j]) (move j s)).Perm (vertices move (j::r) s):=by
 rw[vertices_append]
 change (vertices move r (move j s)++vertices move [j] (walkF move (j::r) s)).Perm (s::vertices move r (move j s))
 rw[h]
 change (vertices move r (move j s)++[s]).Perm ([s]++vertices move r (move j s))
 exact List.perm_append_comm
theorem rotation_terms_path {V A:Type}(move:A→V→V)(E:V→K)(l r:List A)(s:V)
 (h:walkF move (l++r) s=s):
 rotTerms move E l.length (s,l++r)=
 (vertices move l s).map (fun v=>wgt (E v) ((vertices move (l++r) s).map E)):=by
 induction l generalizing r s with
 |nil=>rfl
 |cons j l ih=>
   change term move E (s,j::(l++r))::rotTerms move E l.length (move j s,(l++r)++[j])=
    wgt (E s) ((vertices move (j::(l++r)) s).map E)::
     (vertices move l (move j s)).map (fun v=>wgt (E v) ((vertices move (j::(l++r)) s).map E))
   have hc:walkF move ((l++r)++[j]) (move j s)=move j s:=rotated_closed move j (l++r) s h
   have hP:((vertices move ((l++r)++[j]) (move j s)).map E).Perm
     ((vertices move (j::(l++r)) s).map E):=List.Perm.map E (rotated_path_perm move j (l++r) s h)
   have hA:=ih (r++[j]) (move j s) (by rw[←List.append_assoc];exact hc)
   rw[←List.append_assoc] at hA
   rw[hA]
   unfold term
   congr 1
   apply List.map_congr_left
   intro v _
   exact weight_perm (E v) hP
theorem rotation_cycle_zero {V A:Type}(move:A→V→V)(E:V→K)(w:List A)(s:V)
 (h:walkF move w s=s)(hN:((vertices move w s).map E).Nodup)(hL:2≤w.length):
 (rotTerms move E w.length (s,w)).sum=0:=by
 have he:=rotation_terms_path move E w [] s (by simpa using h)
 simp only[List.append_nil] at he
 rw[he]
 have hC:((vertices move w s).map E).length=w.length:=by rw[List.length_map,path_length]
 have hZ:=lagrange_zero ((vertices move w s).map E) hN (by omega)
 unfold sumW at hZ
 rw[List.map_map] at hZ
 exact hZ
theorem sum_zero_map {X:Type}(xs:List X):(xs.map (fun _=>(0:K))).sum=0:=by
 induction xs with
 |nil=>rfl
 |cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];grind
def nscale (a:K):Nat→K
 |0=>0
 |n+1=>a+nscale a n
theorem nscale_pos (a:K)(ha:0<a)(n:Nat)(hn:0<n):0<nscale a n:=by
 induction n with
 |zero=>omega
 |succ n ih=>
   rw[nscale]
   by_cases h:n=0
   · subst n;unfold nscale;grind
   · have hh:=ih (by omega);grind
theorem nscale_neg (a:K)(ha:a<0)(n:Nat)(hn:0<n):nscale a n<0:=by
 induction n with
 |zero=>omega
 |succ n ih=>
   rw[nscale]
   by_cases h:n=0
   · subst n;unfold nscale;grind
   · have hh:=ih (by omega);grind
theorem total_rotation {V A:Type}(move:A→V→V)(E:V→K)(ps:List (V×List A))
 (hp:(ps.map (rot move)).Perm ps)(N:Nat):
 (ps.map (fun p=>(rotTerms move E N p).sum)).sum=
 nscale ((ps.map (term move E)).sum) N:=by
 induction N with
 |zero=>
   change (ps.map (fun _=>(0:K))).sum=0
   exact sum_zero_map ps
 |succ N ih=>
   change (ps.map (fun p=>term move E p+(rotTerms move E N (rot move p)).sum)).sum=_
   rw[list_sum_add]
   have hh:=sum_perm (fun p=>(rotTerms move E N p).sum) hp
   rw[List.map_map] at hh
   change (ps.map (fun p=>(rotTerms move E N (rot move p)).sum)).sum=
     (ps.map (fun p=>(rotTerms move E N p).sum)).sum at hh
   rw[hh,ih,nscale]
theorem aggregate_cycle_cancel {V A:Type}(move:A→V→V)(E:V→K)(ps:List (V×List A))
 (hp:(ps.map (rot move)).Perm ps)(M:Nat)(hM:2≤M)
 (hc:∀p,p∈ps→walkF move p.2 p.1=p.1)
 (hl:∀p,p∈ps→p.2.length=M)
 (hn:∀p,p∈ps→((vertices move p.2 p.1).map E).Nodup):
 (ps.map (term move E)).sum=0:=by
 have hT:=total_rotation move E ps hp M
 have hz:(ps.map (fun p=>(rotTerms move E M p).sum)).sum=0:=by
   have hh:ps.map (fun p=>(rotTerms move E M p).sum)=ps.map (fun _=>(0:K)):=by
     apply List.map_congr_left
     intro p hP
     rw[←hl p hP]
     exact rotation_cycle_zero move E p.2 p.1 (hc p hP) (hn p hP) (by rw[hl p hP];exact hM)
   rw[hh]
   exact sum_zero_map ps
 rw[hz] at hT
 let a:K:=(ps.map (term move E)).sum
 change 0=nscale a M at hT
 change a=0
 by_cases h:a=0
 · exact h
 · exfalso
   by_cases hp0:0<a
   · have hh:=nscale_pos a hp0 M (by omega);grind
   · have hn0:a<0:=by grind
     have hh:=nscale_neg a hn0 M (by omega);grind
end ThermalCycle
#print axioms ThermalCycle.rotation_terms_path
#print axioms ThermalCycle.rotation_cycle_zero
#print axioms ThermalCycle.aggregate_cycle_cancel

