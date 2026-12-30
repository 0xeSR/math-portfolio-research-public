import SmartTight
namespace SmartNetwork
open Lean.Grind SmartTight
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_add {n:Nat}(f g:Fin n→K):sumV (fun i=>f i+g i)=sumV f+sumV g:=by
 induction n with
 | zero=>simp[sumV];grind
 | succ n ih=>simp only[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_sub {n:Nat}(f g:Fin n→K):sumV (fun i=>f i-g i)=sumV f-sumV g:=by
 induction n with
 | zero=>simp[sumV];grind
 | succ n ih=>simp only[sumV,ih];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_comm {n m:Nat}(f:Fin n→Fin m→K):
 sumV (fun i=>sumV (f i))=sumV (fun j=>sumV (fun i=>f i j)):=by
 induction n with
 | zero=>simp[sumV,sumV_zero]
 | succ n ih=>
   simp only[sumV]
   rw[ih]
   symm
   exact sum_add _ _
structure Network (n m:Nat) where
 src:Fin m→Fin n
 dst:Fin m→Fin n
 weight:Fin m→K
 bdry:Fin n→Prop
def zeroBd {n m:Nat}(G:Network (K:=K) n m)(f:Fin n→K):Prop:=∀i,G.bdry i→f i=0
def bil {n m:Nat}(G:Network (K:=K) n m)(f g:Fin n→K):K:=
 sumV (fun e=>G.weight e*(f (G.src e)-f (G.dst e))*(g (G.src e)-g (G.dst e)))
def energy {n m:Nat}(G:Network (K:=K) n m)(f:Fin n→K):K:=bil G f f
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bil_symm {n m:Nat}(G:Network (K:=K) n m)(f g:Fin n→K):bil G f g=bil G g f:=by
 unfold bil;congr 1;funext i <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bil_add {n m:Nat}(G:Network (K:=K) n m)(f g h:Fin n→K):bil G (fun i=>f i+g i) h=bil G f h+bil G g h:=by
 unfold bil;rw[←sum_add];congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bil_sub {n m:Nat}(G:Network (K:=K) n m)(f g h:Fin n→K):bil G (fun i=>f i-g i) h=bil G f h-bil G g h:=by
 unfold bil;rw[←sum_sub];congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bil_scale {n m:Nat}(G:Network (K:=K) n m)(a:K)(f g:Fin n→K):bil G (fun i=>a*f i) g=a*bil G f g:=by
 unfold bil;rw[←sumV_mul_left];congr 1;funext i;grind
theorem bil_nonneg {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0≤G.weight e)(f:Fin n→K):0≤energy G f:=by
 unfold energy bil
 apply sumV_nonneg
 intro i
 have hl:=sq_nonneg (f (G.src i)-f (G.dst i))
 have hp:=OrderedRing.mul_nonneg (hw i) hl
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem energy_expand {n m:Nat}(G:Network (K:=K) n m)(f g:Fin n→K):
 energy G (fun i=>f i+g i)=energy G f+2*bil G f g+energy G g:=by
 unfold energy
 rw[bil_add,bil_symm G f (fun i=>f i+g i),bil_add,bil_symm G g (fun i=>f i+g i),bil_add,bil_symm G g f]
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem energy_scale {n m:Nat}(G:Network (K:=K) n m)(a:K)(f:Fin n→K):
 energy G (fun i=>a*f i)=a*a*energy G f:=by
 unfold energy
 rw[bil_scale,bil_symm,bil_scale]
 grind
def harmonic {n m:Nat}(G:Network (K:=K) n m)(h:Fin n→K):Prop:=∀w,zeroBd G w→bil G h w=0
def green {n m:Nat}(G:Network (K:=K) n m)(p:Fin n)(g:Fin n→K):Prop:=zeroBd G g∧∀w,zeroBd G w→bil G g w=w p
theorem harmonic_min {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0≤G.weight e)(h v:Fin n→K)(hh:harmonic G h)
 (hb:∀i,G.bdry i→v i=h i):energy G h≤energy G v:=by
 let w:=fun i=>v i-h i
 have hwB:zeroBd G w:=by intro i hi;unfold w;rw[hb i hi];grind
 have he:(fun i=>h i+w i)=v:=by funext i;unfold w;grind
 have hex:=energy_expand G h w
 rw[he,hh w hwB] at hex
 have hn:=bil_nonneg G hw w
 grind
theorem green_pos {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0≤G.weight e)
 (hpd:∀w,zeroBd G w→energy G w=0→∀i,w i=0)
 (p:Fin n)(hp:¬G.bdry p)(g:Fin n→K)(hg:green G p g):0<g p:=by
 have he:energy G g=g p:=hg.2 g hg.1
 have hn:=bil_nonneg G hw g
 by_cases hh:0<g p
 · exact hh
 · have he0:energy G g=0:=by grind
   have hz:=hpd g hg.1 he0
   let w:Fin n→K:=fun i=>if i=p then 1 else 0
   have hb:zeroBd G w:=by
     intro i hi
     by_cases h:i=p
     · subst i;exact False.elim (hp hi)
     · simp[w,h]
   have hw1:w p=1:=by simp[w]
   have hx:=hg.2 w hb
   have hzfun:g=(fun _=>0):=funext hz
   rw[hzfun] at hx
   unfold bil at hx
   have hzsum:(fun e=>G.weight e*((0:K)-0)*(w (G.src e)-w (G.dst e)))=(fun _=>0):=by funext e;grind
   rw[hzsum,sumV_zero,hw1] at hx
   grind
theorem green_cost {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0≤G.weight e)
 (h g:Fin n→K)(hh:harmonic G h)(p:Fin n)(hg:green G p g)(hr:0<g p)
 (z:K):
 (∃v,(∀i,G.bdry i→v i=h i)∧v p=z∧energy G v=energy G h+(z-h p)*(z-h p)/(g p))∧
 (∀v,(∀i,G.bdry i→v i=h i)→v p=z→energy G h+(z-h p)*(z-h p)/(g p)≤energy G v):=by
 let a:K:=(z-h p)/(g p)
 let vstar:=fun i=>h i+a*g i
 have ha:a*g p=z-h p:=by unfold a;grind
 have hvp:vstar p=z:=by unfold vstar;grind
 have hvb:∀i,G.bdry i→vstar i=h i:=by intro i hi;unfold vstar;rw[hg.1 i hi];grind
 have hgb:zeroBd G (fun i=>a*g i):=by intro i hi;change a*g i=0;rw[hg.1 i hi];grind
 have hge:energy G g=g p:=hg.2 g hg.1
 have hea:energy G (fun i=>a*g i)=(z-h p)*(z-h p)/(g p):=by
   rw[energy_scale,hge];unfold a;grind
 have hve:=energy_expand G h (fun i=>a*g i)
 rw[hh _ hgb,hea] at hve
 have hvstar:energy G vstar=energy G h+(z-h p)*(z-h p)/(g p):=by unfold vstar;grind
 refine ⟨⟨vstar,hvb,hvp,hvstar⟩,?_⟩
 intro v hvb' hvp'
 let w:=fun i=>v i-vstar i
 have hwB:zeroBd G w:=by intro i hi;unfold w;rw[hvb' i hi,hvb i hi];grind
 have hwp:w p=0:=by unfold w;rw[hvp',hvp];grind
 have hcross:bil G vstar w=0:=by
   unfold vstar
   rw[bil_add,bil_scale,hh _ hwB,hg.2 _ hwB,hwp];grind
 have hsum:(fun i=>vstar i+w i)=v:=by funext i;unfold w;grind
 have hx:=energy_expand G vstar w
 rw[hsum,hcross,hvstar] at hx
 have hn:=bil_nonneg G hw w
 grind
inductive Reach {n m:Nat}(G:Network (K:=K) n m):Fin n→Fin n→Prop
 | refl (i):Reach G i i
 | forward (i j k)(e:Fin m)(hs:G.src e=j)(ht:G.dst e=k)(h:Reach G i j):Reach G i k
 | backward (i j k)(e:Fin m)(hs:G.dst e=j)(ht:G.src e=k)(h:Reach G i j):Reach G i k
theorem edge_energy_zero {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)
 (w:Fin n→K)(he:energy G w=0)(e:Fin m):w (G.src e)=w (G.dst e):=by
 have hn:∀e,0≤G.weight e*(w (G.src e)-w (G.dst e))*(w (G.src e)-w (G.dst e)):=by
   intro e
   have hh:=OrderedRing.mul_nonneg (by have:=hw e;grind:0≤G.weight e) (sq_nonneg (w (G.src e)-w (G.dst e)))
   grind
 have hle:=sumV_coord_le _ hn e
 change G.weight e*(w (G.src e)-w (G.dst e))*(w (G.src e)-w (G.dst e))≤energy G w at hle
 rw[he] at hle
 have heq:=hn e
 have hp:=hw e
 by_cases h:w (G.src e)=w (G.dst e)
 · exact h
 · have hd:(w (G.src e)-w (G.dst e))≠0:=by grind
   have hsq:=sq_nonneg (w (G.src e)-w (G.dst e))
   have hsp:0<(w (G.src e)-w (G.dst e))*(w (G.src e)-w (G.dst e)):=by
     by_cases hh:0<w (G.src e)-w (G.dst e)
     · exact OrderedRing.mul_pos hh hh
     · have hh':0< -(w (G.src e)-w (G.dst e)):=by grind
       have hh'' :=OrderedRing.mul_pos hh' hh'
       grind
   have hm:=OrderedRing.mul_pos hp hsp
   grind
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reachable_equal {n m:Nat}(G:Network (K:=K) n m)(w:Fin n→K)
 (hedge:∀e,w (G.src e)=w (G.dst e))(i j:Fin n)(h:Reach G i j):w i=w j:=by
 induction h with
 | refl=>rfl
 | forward j k e hs ht h ih=>rw[←ht,←hedge e,hs];exact ih
 | backward j k e hs ht h ih=>rw[←ht,hedge e,hs];exact ih
theorem connected_definite {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(w:Fin n→K)(hb:zeroBd G w)(he:energy G w=0):∀i,w i=0:=by
 intro i
 obtain ⟨j,hj,hr⟩:=hc i
 rw[reachable_equal G w (edge_energy_zero G hw w he) i j hr,hb j hj]
def vectorEnergy {n m d:Nat}(G:Network (K:=K) n m)(v:Fin n→Vec (K:=K) d):K:=
 sumV (fun e=>G.weight e*distSq (v (G.src e)) (v (G.dst e)))
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem vectorEnergy_components {n m d:Nat}(G:Network (K:=K) n m)(v:Fin n→Vec (K:=K) d):
 vectorEnergy G v=sumV (fun k=>energy G (fun i=>v i k)):=by
 unfold vectorEnergy energy bil distSq
 have he:(fun e=>G.weight e*sumV (fun i=>(v (G.src e) i-v (G.dst e) i)*(v (G.src e) i-v (G.dst e) i)))=
   (fun e=>sumV (fun i=>G.weight e*(v (G.src e) i-v (G.dst e) i)*(v (G.src e) i-v (G.dst e) i))):=by
   funext e
   rw[←sumV_mul_left]
   congr 1
   funext i
   grind
 rw[he,sum_comm]
theorem vector_green_cost {n m d:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)
 (h:Fin n→Vec (K:=K) d)(hh:∀k,harmonic G (fun i=>h i k))
 (p:Fin n)(hp:¬G.bdry p)(g:Fin n→K)(hg:green G p g)(z:Vec (K:=K) d):
 (∃v,(∀i,G.bdry i→v i=h i)∧v p=z∧vectorEnergy G v=vectorEnergy G h+distSq z (h p)/(g p))∧
 (∀v,(∀i,G.bdry i→v i=h i)→v p=z→vectorEnergy G h+distSq z (h p)/(g p)≤vectorEnergy G v):=by
 have hw0:∀e,0≤G.weight e:=fun e=>by have:=hw e;grind
 have hr:=green_pos G hw0 (connected_definite G hw hc) p hp g hg
 have hcost:=fun k=>green_cost G hw0 (fun i=>h i k) g (hh k) p hg hr (z k)
 let chooseV:=fun k=>Classical.choose (hcost k).1
 have spec:∀k,(∀i,G.bdry i→chooseV k i=h i k)∧chooseV k p=z k∧energy G (chooseV k)=energy G (fun i=>h i k)+(z k-h p k)*(z k-h p k)/(g p):=fun k=>Classical.choose_spec (hcost k).1
 have hid:sumV (fun k=>energy G (fun i=>h i k)+(z k-h p k)*(z k-h p k)/(g p))=vectorEnergy G h+distSq z (h p)/(g p):=by
   rw[sum_add,vectorEnergy_components];unfold distSq
   have he:(fun k=>(z k-h p k)*(z k-h p k)/(g p))=(fun k=>(g p)⁻¹*((z k-h p k)*(z k-h p k))):=by funext k;grind
   rw[he,sumV_mul_left];grind
 refine ⟨⟨fun i k=>chooseV k i,?_,?_,?_⟩,?_⟩
 · intro i hi;funext k;exact (spec k).1 i hi
 · funext k;exact (spec k).2.1
 · rw[vectorEnergy_components,←hid]
   congr 1
   funext k
   exact (spec k).2.2
 · intro v hb hv
   rw[←hid,vectorEnergy_components]
   apply sumV_mono
   intro k
   exact (hcost k).2 (fun i=>v i k) (fun i hi=>congrFun (hb i hi) k) (congrFun hv k)
#print axioms SmartNetwork.vector_green_cost
#print axioms SmartNetwork.connected_definite
structure SPD (n:Nat) where
 B:Vec (K:=K) n→Vec (K:=K) n→K
 symm:∀x y,B x y=B y x
 add:∀x y z,B (fun i=>x i+y i) z=B x z+B y z
 scale:∀a x y,B (fun i=>a*x i) y=a*B x y
 pos:∀x,(∃i,x i≠0)→0<B x x
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem spd_zero {n:Nat}(A:SPD (K:=K) n)(y:Vec (K:=K) n):A.B (fun _=>0) y=0:=by
 have h:=A.scale 0 y y
 have he:(fun i=>(0:K)*y i)=(fun _=>0):=by funext i;grind
 rw[he] at h;grind
def head {n:Nat}:Vec (K:=K) (n+1):=fun i=>if i.val=0 then 1 else 0
def lift {n:Nat}(x:Vec (K:=K) n):Vec (K:=K) (n+1):=fun i=>if h:i.val=0 then 0 else x ⟨i.val-1,by omega⟩
def tail {n:Nat}(x:Vec (K:=K) (n+1)):Vec (K:=K) n:=fun i=>x ⟨i.val+1,by omega⟩
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem head_zero {n:Nat}:head (K:=K) (n:=n) 0=1:=by simp[head]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_zero {n:Nat}(x:Vec (K:=K) n):lift x 0=0:=by simp[lift]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_add {n:Nat}(x y:Vec (K:=K) n):lift (fun i=>x i+y i)=(fun i=>lift x i+lift y i):=by
 funext i
 by_cases h:i.val=0
 · simp[lift,h];grind
 · simp[lift,h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem lift_scale {n:Nat}(a:K)(x:Vec (K:=K) n):lift (fun i=>a*x i)=(fun i=>a*lift x i):=by
 funext i
 by_cases h:i.val=0
 · simp[lift,h];grind
 · simp[lift,h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tail_lift {n:Nat}(x:Vec (K:=K) n):tail (lift x)=x:=by
 funext i
 unfold tail lift
 have h:((⟨i.val+1,by omega⟩:Fin (n+1)).val)≠0:=by simp
 simp only[h]
 congr 1
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem head_tail {n:Nat}(x:Vec (K:=K) (n+1)):
 (fun i=>x 0*head i+lift (tail x) i)=x:=by
 funext i
 by_cases h:i.val=0
 · have hi:i=0:=Fin.ext h
   subst i
   simp[head,lift];grind
 · simp[head,lift,tail,h]
   have he:(⟨i.val-1+1,by have:=i.isLt;omega⟩:Fin (n+1))=i:=Fin.ext (by exact Nat.sub_add_cancel (by omega))
   rw[he];grind
def ortho {n:Nat}(A:SPD (K:=K) (n+1))(x:Vec (K:=K) n):Vec (K:=K) (n+1):=
 fun i=>lift x i+(-(A.B (lift x) head)/(A.B head head))*head i
theorem head_pos {n:Nat}(A:SPD (K:=K) (n+1)):0<A.B head head:=A.pos _ ⟨0,by rw[head_zero];grind⟩
theorem ortho_head {n:Nat}(A:SPD (K:=K) (n+1))(x:Vec (K:=K) n):A.B (ortho A x) head=0:=by
 unfold ortho
 rw[A.add,A.scale]
 have hh:=head_pos A
 grind
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ortho_add {n:Nat}(A:SPD (K:=K) (n+1))(x y:Vec (K:=K) n):
 ortho A (fun i=>x i+y i)=(fun i=>ortho A x i+ortho A y i):=by
 unfold ortho
 rw[lift_add,A.add]
 funext i;grind
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ortho_scale {n:Nat}(A:SPD (K:=K) (n+1))(a:K)(x:Vec (K:=K) n):
 ortho A (fun i=>a*x i)=(fun i=>a*ortho A x i):=by
 unfold ortho
 rw[lift_scale,A.scale]
 funext i;grind
omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem ortho_tail {n:Nat}(A:SPD (K:=K) (n+1))(x:Vec (K:=K) n):tail (ortho A x)=x:=by
 funext i
 unfold tail ortho
 have hh:=congrFun (tail_lift x) i
 unfold tail at hh
 rw[hh]
 have hc:head (K:=K) (n:=n) ⟨i.val+1,by omega⟩=0:=by simp[head]
 rw[hc];grind
def schur {n:Nat}(A:SPD (K:=K) (n+1)):SPD (K:=K) n where
 B x y:=A.B (ortho A x) (ortho A y)
 symm x y:=A.symm _ _
 add x y z:=by rw[ortho_add,A.add]
 scale a x y:=by rw[ortho_scale,A.scale]
 pos x hx:=by
   apply A.pos
   obtain ⟨i,hi⟩:=hx
   refine ⟨⟨i.val+1,by omega⟩,?_⟩
   have hh:=congrFun (ortho_tail A x) i
   unfold tail at hh
   rw[hh];exact hi
structure LinearF (n:Nat) where
 F:Vec (K:=K) n→K
 add:∀x y,F (fun i=>x i+y i)=F x+F y
 scale:∀a x,F (fun i=>a*x i)=a*F x
def restrictF {n:Nat}(A:SPD (K:=K) (n+1))(L:LinearF (K:=K) (n+1)):LinearF (K:=K) n where
 F x:=L.F (ortho A x)
 add x y:=by rw[ortho_add,L.add]
 scale a x:=by rw[ortho_scale,L.scale]
theorem spd_solve {n:Nat}(A:SPD (K:=K) n)(L:LinearF (K:=K) n):
 ∃x,∀y,A.B x y=L.F y:=by
 induction n with
 | zero=>
   refine ⟨fun _=>0,?_⟩
   intro y
   rw[spd_zero]
   have h:=L.scale 0 y
   have he:(fun i=>(0:K)*y i)=y:=by funext i;exact Fin.elim0 i
   rw[he] at h
   grind
 | succ n ih=>
   let C:=A.B head head
   have hC:0<C:=head_pos A
   let t:=L.F head/C
   have ht:t*C=L.F head:=by unfold t;grind
   obtain ⟨u,hu⟩:=ih (schur A) (restrictF A L)
   let x:=fun i=>t*head i+ortho A u i
   refine ⟨x,?_⟩
   have hhead:A.B x head=L.F head:=by
     unfold x
     rw[A.add,A.scale,ortho_head]
     change t*C+0=L.F head
     grind
   have hortho:∀z,A.B x (ortho A z)=L.F (ortho A z):=by
     intro z
     unfold x
     rw[A.add,A.scale,A.symm head,ortho_head]
     have hh:=hu z
     change A.B (ortho A u) (ortho A z)=L.F (ortho A z) at hh
     rw[hh]
     grind
   have hlift:∀z,A.B x (lift z)=L.F (lift z):=by
     intro z
     let c:=-(A.B (lift z) head)/(A.B head head)
     have ho:(fun i=>lift z i+c*head i)=ortho A z:=rfl
     have h1:=hortho z
     rw[←ho,A.symm x,A.add,A.scale,A.symm (lift z) x,A.symm head x,hhead,L.add,L.scale] at h1
     grind
   intro y
   have he:=head_tail y
   have hb:=hhead
   have hh:=hlift (tail y)
   rw[←he,A.symm x,A.add,A.scale,A.symm head x,hb,A.symm (lift (tail y)) x,hh,L.add,L.scale]
#print axioms SmartNetwork.spd_solve
noncomputable def innerPart {n m:Nat}(G:Network (K:=K) n m)(v:Vec (K:=K) n):Vec (K:=K) n:=by
 classical
 exact fun i=>if G.bdry i then 0 else v i
noncomputable def boundaryPart {n m:Nat}(G:Network (K:=K) n m)(v:Vec (K:=K) n):Vec (K:=K) n:=by
 classical
 exact fun i=>if G.bdry i then v i else 0
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inner_zeroBd {n m:Nat}(G:Network (K:=K) n m)(v:Vec (K:=K) n):zeroBd G (innerPart G v):=by
 classical
 intro i hi
 simp[innerPart,hi]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inner_id {n m:Nat}(G:Network (K:=K) n m)(v:Vec (K:=K) n)(h:zeroBd G v):innerPart G v=v:=by
 classical
 funext i
 by_cases hi:G.bdry i
 · simp[innerPart,hi,h i hi]
 · simp[innerPart,hi]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem boundary_zero {n m:Nat}(G:Network (K:=K) n m)(v:Vec (K:=K) n)(h:zeroBd G v):boundaryPart G v=fun _=>0:=by
 classical
 funext i
 by_cases hi:G.bdry i
 · simp[boundaryPart,hi,h i hi]
 · simp[boundaryPart,hi]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem part_sum {n m:Nat}(G:Network (K:=K) n m)(v:Vec (K:=K) n):
 (fun i=>innerPart G v i+boundaryPart G v i)=v:=by
 classical
 funext i
 by_cases hi:G.bdry i <;> simp[innerPart,boundaryPart,hi] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inner_add {n m:Nat}(G:Network (K:=K) n m)(x y:Vec (K:=K) n):
 innerPart G (fun i=>x i+y i)=(fun i=>innerPart G x i+innerPart G y i):=by
 classical
 funext i
 by_cases hi:G.bdry i <;> simp[innerPart,hi] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem boundary_add {n m:Nat}(G:Network (K:=K) n m)(x y:Vec (K:=K) n):
 boundaryPart G (fun i=>x i+y i)=(fun i=>boundaryPart G x i+boundaryPart G y i):=by
 classical
 funext i
 by_cases hi:G.bdry i <;> simp[boundaryPart,hi] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem inner_scale {n m:Nat}(G:Network (K:=K) n m)(a:K)(x:Vec (K:=K) n):
 innerPart G (fun i=>a*x i)=(fun i=>a*innerPart G x i):=by
 classical
 funext i
 by_cases hi:G.bdry i <;> simp[innerPart,hi] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem boundary_scale {n m:Nat}(G:Network (K:=K) n m)(a:K)(x:Vec (K:=K) n):
 boundaryPart G (fun i=>a*x i)=(fun i=>a*boundaryPart G x i):=by
 classical
 funext i
 by_cases hi:G.bdry i <;> simp[boundaryPart,hi] <;> grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_add {n:Nat}(x y z:Vec (K:=K) n):dot (fun i=>x i+y i) z=dot x z+dot y z:=by
 unfold dot;rw[←sum_add];congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_scale {n:Nat}(a:K)(x y:Vec (K:=K) n):dot (fun i=>a*x i) y=a*dot x y:=by
 unfold dot;rw[←sumV_mul_left];congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_symm {n:Nat}(x y:Vec (K:=K) n):dot x y=dot y x:=by
 unfold dot;congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_zeros {n:Nat}(x:Vec (K:=K) n):dot x (fun _=>0)=0:=by
 unfold dot
 have he:(fun i=>x i*(0:K))=(fun _=>0):=by funext i;grind
 rw[he,sumV_zero]
theorem dot_nonneg {n:Nat}(x:Vec (K:=K) n):0≤dot x x:=sumV_nonneg _ (fun i=>sq_nonneg (x i))
theorem dot_definite {n:Nat}(x:Vec (K:=K) n)(h:dot x x=0):∀i,x i=0:=by
 intro i
 have hh:=sumV_coord_le (fun i=>x i*x i) (fun i=>sq_nonneg (x i)) i
 change x i*x i≤dot x x at hh
 rw[h] at hh
 by_cases hn:0<x i
 · have hpos:=OrderedRing.mul_pos hn hn
   grind
 · by_cases he:x i=0
   · exact he
   · have hp:0< -x i:=by grind
     have hpp:=OrderedRing.mul_pos hp hp
     grind
noncomputable def graphSPD {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)(hc:∀i,∃j,G.bdry j∧Reach G i j):SPD (K:=K) n where
 B x y:=bil G (innerPart G x) (innerPart G y)+dot (boundaryPart G x) (boundaryPart G y)
 symm x y:=by rw[bil_symm,dot_symm]
 add x y z:=by rw[inner_add,boundary_add,bil_add,dot_add];grind
 scale a x y:=by rw[inner_scale,boundary_scale,bil_scale,dot_scale];grind
 pos x hx:=by
   have hw0:∀e,0≤G.weight e:=fun e=>by have:=hw e;grind
   have h1:=bil_nonneg G hw0 (innerPart G x)
   have h2:=dot_nonneg (boundaryPart G x)
   change 0<energy G (innerPart G x)+dot (boundaryPart G x) (boundaryPart G x)
   by_cases hp:0<energy G (innerPart G x)+dot (boundaryPart G x) (boundaryPart G x)
   · exact hp
   · have he1:energy G (innerPart G x)=0:=by grind
     have he2:dot (boundaryPart G x) (boundaryPart G x)=0:=by grind
     have hzi:=connected_definite G hw hc _ (inner_zeroBd G x) he1
     have hzb:=dot_definite _ he2
     obtain ⟨i,hi⟩:=hx
     have he:=congrFun (part_sum G x) i
     rw[hzi i,hzb i] at he
     grind
def evalF {n:Nat}(p:Fin n):LinearF (K:=K) n where
 F w:=w p
 add _x _y:=rfl
 scale _a _x:=rfl
theorem green_exists {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(p:Fin n):
 ∃g,green G p g:=by
 obtain ⟨x,hx⟩:=spd_solve (graphSPD G hw hc) (evalF p)
 let g:=innerPart G x
 refine ⟨g,inner_zeroBd G x,?_⟩
 intro w hwB
 have hh:=hx w
 change bil G g (innerPart G w)+dot (boundaryPart G x) (boundaryPart G w)=w p at hh
 rw[inner_id G w hwB,boundary_zero G w hwB,dot_zeros] at hh
 grind
noncomputable def harmonicRHS {n m:Nat}(G:Network (K:=K) n m)(f:Vec (K:=K) n):LinearF (K:=K) n where
 F x:= -bil G (innerPart G x) f
 add x y:=by rw[inner_add,bil_add];grind
 scale a x:=by rw[inner_scale,bil_scale];grind
theorem harmonic_exists {n m:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(f:Vec (K:=K) n):∃h,(∀i,G.bdry i→h i=f i)∧harmonic G h:=by
 obtain ⟨x,hx⟩:=spd_solve (graphSPD G hw hc) (harmonicRHS G f)
 let h:=fun i=>f i+innerPart G x i
 refine ⟨h,?_,?_⟩
 · intro i hi;unfold h
   rw[inner_zeroBd G x i hi];grind
 · intro w hwB
   have hh:=hx w
   change bil G (innerPart G x) (innerPart G w)+dot (boundaryPart G x) (boundaryPart G w)= -bil G (innerPart G w) f at hh
   rw[inner_id G w hwB,boundary_zero G w hwB,dot_zeros,bil_symm G w f] at hh
   unfold h
   rw[bil_add]
   grind
theorem full_finite_network_ball {n m d:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(p:Fin n)(hp:¬G.bdry p)(f:Fin n→Vec (K:=K) d):
 ∃h R,0<R∧(∀i,G.bdry i→h i=f i)∧
 (∀v,(∀i,G.bdry i→v i=f i)→vectorEnergy G h≤vectorEnergy G v)∧
 ∀z, (∃v,(∀i,G.bdry i→v i=f i)∧v p=z∧vectorEnergy G v=vectorEnergy G h+distSq z (h p)/R)∧
 (∀v,(∀i,G.bdry i→v i=f i)→v p=z→vectorEnergy G h+distSq z (h p)/R≤vectorEnergy G v):=by
 obtain ⟨g,hg⟩:=green_exists G hw hc p
 let hs:=fun k=>Classical.choose (harmonic_exists G hw hc (fun i=>f i k))
 have hspec:∀k,(∀i,G.bdry i→hs k i=f i k)∧harmonic G (hs k):=fun k=>Classical.choose_spec (harmonic_exists G hw hc (fun i=>f i k))
 let h:=fun i k=>hs k i
 have hb:∀i,G.bdry i→h i=f i:=by intro i hi;funext k;exact (hspec k).1 i hi
 have hh:∀k,harmonic G (fun i=>h i k):=fun k=>(hspec k).2
 have hw0:∀e,0≤G.weight e:=fun e=>by have:=hw e;grind
 have hr:=green_pos G hw0 (connected_definite G hw hc) p hp g hg
 refine ⟨h,g p,hr,hb,?_,?_⟩
 · intro v hv
   rw[vectorEnergy_components,vectorEnergy_components]
   apply sumV_mono
   intro k
   exact harmonic_min G hw0 _ _ (hh k) (fun i hi=>by rw[hv i hi,hb i hi])
 · intro z
   have hh:=vector_green_cost G hw hc h hh p hp g hg z
   obtain ⟨⟨v,hvb,hvp,hve⟩,hmin⟩:=hh
   refine ⟨⟨v,fun i hi=>by rw[hvb i hi,hb i hi],hvp,hve⟩,?_⟩
   intro v hv hvp
   exact hmin v (fun i hi=>by rw[hv i hi,hb i hi]) hvp
#print axioms SmartNetwork.full_finite_network_ball
theorem network_ball_membership {n m d:Nat}(G:Network (K:=K) n m)(hw:∀e,0<G.weight e)
 (hc:∀i,∃j,G.bdry j∧Reach G i j)(p:Fin n)(hp:¬G.bdry p)(f:Fin n→Vec (K:=K) d):
 ∃h R,0<R∧(∀i,G.bdry i→h i=f i)∧
 (∀v,(∀i,G.bdry i→v i=f i)→vectorEnergy G h≤vectorEnergy G v)∧
 ∀z B, (∃v,(∀i,G.bdry i→v i=f i)∧v p=z∧vectorEnergy G v≤B)↔distSq z (h p)≤(B-vectorEnergy G h)*R:=by
 obtain ⟨h,R,hR,hb,hmin,hcost⟩:=full_finite_network_ball G hw hc p hp f
 refine ⟨h,R,hR,hb,hmin,?_⟩
 intro z B
 obtain ⟨⟨v,hvb,hvp,hve⟩,hmin⟩:=hcost z
 have he:(distSq z (h p)/R)*R=distSq z (h p):=by grind
 constructor
 · rintro ⟨w,hwB,hwp,hwe⟩
   have hm:=hmin w hwB hwp
   have hh:distSq z (h p)/R≤B-vectorEnergy G h:=by grind
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hh (by grind:0≤R)
   rw[he] at hmul
   exact hmul
 · intro hle
   refine ⟨v,hvb,hvp,?_⟩
   rw[hve]
   by_cases hh:vectorEnergy G h+distSq z (h p)/R≤B
   · exact hh
   · have hlt:B-vectorEnergy G h<distSq z (h p)/R:=by grind
     have hmul:=OrderedRing.mul_lt_mul_of_pos_right hlt hR
     rw[he] at hmul
     grind
#print axioms SmartNetwork.network_ball_membership
end Field
end SmartNetwork
