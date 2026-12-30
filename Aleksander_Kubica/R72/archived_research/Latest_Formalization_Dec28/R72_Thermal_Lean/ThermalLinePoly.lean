import ThermalPoly
namespace ThermalLinePoly
open ThermalPoly Lean.Grind
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def mix {r:Nat}(x y:Fin r→K)(t:K):Fin r→K:=fun i=>x i+t*(y i-x i)
theorem mix_zero {r:Nat}(x y:Fin r→K):mix x y 0=x:=by funext i;unfold mix;grind
theorem mix_one {r:Nat}(x y:Fin r→K):mix x y 1=y:=by funext i;unfold mix;grind
def LinePoly {r:Nat}(f:(Fin r→K)→K):Prop:=
 ∀x y,∃p:List K,∀t,f (mix x y t)=eval t p
theorem line_const {r:Nat}(a:K):LinePoly (r:=r) (fun _=>a):=by
 intro x y
 exact ⟨[a],fun t=>(eval_const t a).symm⟩
theorem line_coord {r:Nat}(i:Fin r):LinePoly (K:=K) (fun x=>x i):=by
 intro x y
 exact ⟨[x i,y i-x i], fun t=>(eval_linear t (x i) (y i-x i)).symm⟩
theorem line_add {r:Nat}(f g:(Fin r→K)→K)(hf:LinePoly f)(hg:LinePoly g):LinePoly (fun x=>f x+g x):=by
 intro x y
 obtain ⟨p,hp⟩:=hf x y
 obtain ⟨q,hq⟩:=hg x y
 refine ⟨ThermalPoly.add p q,?_⟩
 intro t
 change f (mix x y t)+g (mix x y t)=eval t (ThermalPoly.add p q)
 rw[eval_add,hp,hq]
theorem line_scale {r:Nat}(a:K)(f:(Fin r→K)→K)(hf:LinePoly f):LinePoly (fun x=>a*f x):=by
 intro x y
 obtain ⟨p,hp⟩:=hf x y
 refine ⟨scale a p,?_⟩
 intro t
 change a*f (mix x y t)=eval t (scale a p)
 rw[eval_scale,hp]
theorem line_mul {r:Nat}(f g:(Fin r→K)→K)(hf:LinePoly f)(hg:LinePoly g):LinePoly (fun x=>f x*g x):=by
 intro x y
 obtain ⟨p,hp⟩:=hf x y
 obtain ⟨q,hq⟩:=hg x y
 refine ⟨ThermalPoly.mul p q,?_⟩
 intro t
 change f (mix x y t)*g (mix x y t)=eval t (ThermalPoly.mul p q)
 rw[eval_mul,hp,hq]
theorem line_sub {r:Nat}(f g:(Fin r→K)→K)(hf:LinePoly f)(hg:LinePoly g):LinePoly (fun x=>f x-g x):=by
 have H:=line_add f (fun x=> (-1:K)*g x) hf (line_scale _ _ hg)
 have he:(fun x=>f x-g x)=(fun x=>f x+(-1:K)*g x):=by funext x;grind
 rw[he]
 exact H
theorem line_sum {r:Nat}{X:Type}(xs:List X)(f:X→(Fin r→K)→K)(hf:∀i,i∈xs→LinePoly (f i)):
 LinePoly (fun x=>(xs.map (fun i=>f i x)).sum):=by
 induction xs with
 |nil=>exact line_const 0
 |cons i r ih=>
   exact line_add _ _ (hf i List.mem_cons_self) (ih (fun j hj=>hf j (List.mem_cons_of_mem i hj)))
theorem line_prod {r:Nat}{X:Type}(xs:List X)(f:X→(Fin r→K)→K)(hf:∀i,i∈xs→LinePoly (f i)):
 LinePoly (fun x=>(xs.map (fun i=>f i x)).prod):=by
 induction xs with
 |nil=>exact line_const 1
 |cons i r ih=>
   exact line_mul _ _ (hf i List.mem_cons_self) (ih (fun j hj=>hf j (List.mem_cons_of_mem i hj)))
def LineOpen {r:Nat}(U:(Fin r→K)→Prop):Prop:=
 ∀x y,U x→∃e:K,0<e∧∀t,0<t→t<e→U (mix x y t)
theorem open_nonzero {r:Nat}(f:(Fin r→K)→K)(hf:LinePoly f):LineOpen (fun x=>f x≠0):=by
 intro x y hx
 obtain ⟨p,hp⟩:=hf x y
 have he:eval 0 p≠0:=by rw[←hp,mix_zero];exact hx
 obtain ⟨e,he,hT⟩:=polynomial_nonzero_near_zero p ⟨0,he⟩
 exact ⟨e,he,fun t ht hte=>by change f (mix x y t)≠0;rw[hp];exact hT t ht hte⟩
theorem open_inter {r:Nat}(U V:(Fin r→K)→Prop)(hU:LineOpen U)(hV:LineOpen V):
 LineOpen (fun x=>U x∧V x):=by
 intro x y hx
 obtain ⟨a,ha,hA⟩:=hU x y hx.1
 obtain ⟨b,hb,hB⟩:=hV x y hx.2
 obtain ⟨e,he,h1,h2⟩:=small_positive_window a b ha hb
 exact ⟨e,he,fun t ht hte=>⟨hA t ht (Std.lt_of_lt_of_le hte h1),hB t ht (Std.lt_of_lt_of_le hte h2)⟩⟩
theorem open_all {r:Nat}(fs:List ((Fin r→K)→K))(hf:∀f,f∈fs→LinePoly f):
 LineOpen (fun x=>∀f,f∈fs→f x≠0):=by
 induction fs with
 |nil=>intro x y hx;exact ⟨1,by grind,fun _ _ _ f hf=>False.elim (List.not_mem_nil hf)⟩
 |cons f fs ih=>
   have hP:=open_inter (fun x=>f x≠0) (fun x=>∀g,g∈fs→g x≠0)
     (open_nonzero f (hf _ List.mem_cons_self)) (ih (fun g hg=>hf g (List.mem_cons_of_mem _ hg)))
   have he:(fun x=>∀g,g∈f::fs→g x≠0)=(fun x=>f x≠0∧∀g,g∈fs→g x≠0):=by
     funext x;apply propext
     constructor
     · intro h;exact ⟨h _ List.mem_cons_self,fun g hg=>h g (List.mem_cons_of_mem _ hg)⟩
     · intro h g hg
       rw[List.mem_cons] at hg
       rcases hg with rfl|hg
       · exact h.1
       · exact h.2 g hg
   rw[he]
   exact hP
theorem avoid_poly_list {r:Nat}(U:(Fin r→K)→Prop)(hU:LineOpen U)(hn:∃x,U x)
 (fs:List ((Fin r→K)→K))(hf:∀f,f∈fs→LinePoly f)(hNZ:∀f,f∈fs→∃x,f x≠0):
 ∃x,U x∧∀f,f∈fs→f x≠0:=by
 induction fs with
 |nil=>obtain ⟨x,hx⟩:=hn;exact ⟨x,hx,fun f h=>False.elim (List.not_mem_nil h)⟩
 |cons f fs ih=>
   have hLP:∀g,g∈fs→LinePoly g:=fun g hg=>hf g (List.mem_cons_of_mem _ hg)
   obtain ⟨x,hx,hTail⟩:=ih hLP (fun g hg=>hNZ g (List.mem_cons_of_mem _ hg))
   obtain ⟨y,hy⟩:=hNZ f List.mem_cons_self
   have hP:=open_inter U (fun x=>∀g,g∈fs→g x≠0) hU (open_all fs hLP)
   obtain ⟨e1,he1,hOpen⟩:=hP x y ⟨hx,hTail⟩
   obtain ⟨p,hp⟩:=hf f List.mem_cons_self x y
   have h1:eval 1 p≠0:=by rw[←hp,mix_one];exact hy
   obtain ⟨e2,he2,hPoly⟩:=polynomial_nonzero_near_zero p ⟨1,h1⟩
   obtain ⟨e,he,hE1,hE2⟩:=small_positive_window e1 e2 he1 he2
   let t:=e/2
   have ht:0<t:=by unfold t;grind
   have ht1:t<e1:=by unfold t;grind
   have ht2:t<e2:=by unfold t;grind
   have hO:=hOpen t ht ht1
   refine ⟨mix x y t,hO.1,?_⟩
   intro g hg
   rw[List.mem_cons] at hg
   rcases hg with rfl|hg
   · rw[hp];exact hPoly t ht ht2
   · exact hO.2 g hg
theorem linear_between (x y lo hi:K)(hlo:lo<x)(hhi:x<hi):
 ∃e:K,0<e∧∀t,0<t→t<e→lo<x+t*(y-x)∧x+t*(y-x)<hi:=by
 let D:=mag (y-x)+1
 have hD:0<D:=by have h:=(mag_bounds (y-x)).1;unfold D;grind
 have hA:0<(x-lo)/D:=by rw[Field.div_eq_mul_inv];exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hD)
 have hB:0<(hi-x)/D:=by rw[Field.div_eq_mul_inv];exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hD)
 obtain ⟨e,he,hEA,hEB⟩:=small_positive_window _ _ hA hB
 refine ⟨e,he,?_⟩
 intro t ht hte
 have h1:=OrderedRing.mul_lt_mul_of_pos_right (show t<(x-lo)/D by grind) hD
 have h2:=OrderedRing.mul_lt_mul_of_pos_right (show t<(hi-x)/D by grind) hD
 have he1:(x-lo)/D*D=x-lo:=by grind
 have he2:(hi-x)/D*D=hi-x:=by grind
 rw[he1] at h1
 rw[he2] at h2
 have hM:=mag_bounds (y-x)
 have hL:=OrderedRing.mul_le_mul_of_nonneg_left hM.2.1 (Std.le_of_lt ht)
 have hR:=OrderedRing.mul_le_mul_of_nonneg_left hM.2.2 (Std.le_of_lt ht)
 unfold D at h1 h2
 grind
theorem finite_windows {X:Type}(xs:List X)(P:X→K→Prop)
 (h:∀x,x∈xs→∃e:K,0<e∧∀t,0<t→t<e→P x t):
 ∃e:K,0<e∧∀t,0<t→t<e→∀x,x∈xs→P x t:=by
 induction xs with
 |nil=>exact ⟨1,by grind,fun t ht hte x hx=>False.elim (List.not_mem_nil hx)⟩
 |cons x xs ih=>
   obtain ⟨a,ha,hA⟩:=h x List.mem_cons_self
   obtain ⟨b,hb,hB⟩:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
   obtain ⟨e,he,h1,h2⟩:=small_positive_window a b ha hb
   refine ⟨e,he,?_⟩
   intro t ht hte y hy
   rw[List.mem_cons] at hy
   rcases hy with rfl|hy
   · exact hA t ht (Std.lt_of_lt_of_le hte h1)
   · exact hB t ht (Std.lt_of_lt_of_le hte h2) y hy
def box {r:Nat}(c:Fin r→K)(ε:K)(x:Fin r→K):Prop:=∀i,c i-ε<x i∧x i<c i+ε
theorem box_open {r:Nat}(c:Fin r→K)(ε:K):LineOpen (box c ε):=by
 intro x y hx
 obtain ⟨e,he,hT⟩:=finite_windows (List.finRange r)
    (fun i t=>c i-ε<mix x y t i∧mix x y t i<c i+ε)
    (fun i _=>linear_between (x i) (y i) (c i-ε) (c i+ε) (hx i).1 (hx i).2)
 exact ⟨e,he,fun t ht hte i=>hT t ht hte i (List.mem_finRange i)⟩
theorem avoid_in_box {r:Nat}(c:Fin r→K)(ε:K)(he:0<ε)
 (fs:List ((Fin r→K)→K))(hf:∀f,f∈fs→LinePoly f)(hNZ:∀f,f∈fs→∃x,f x≠0):
 ∃x,box c ε x∧∀f,f∈fs→f x≠0:=by
 apply avoid_poly_list (box c ε) (box_open c ε) _ fs hf hNZ
 exact ⟨c,fun i=>by grind⟩
end ThermalLinePoly
#print axioms ThermalLinePoly.avoid_poly_list
#print axioms ThermalLinePoly.avoid_in_box

