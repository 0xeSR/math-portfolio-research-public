import Std
namespace GilbertColour
open Lean.Grind
set_option autoImplicit false
set_option linter.unusedVariables false
def sumN : {n:Nat}→(Fin n→Nat)→Nat
  | 0,_=>0
  | n+1,f=>f 0+sumN (fun i=>f i.succ)
theorem sum_add {n:Nat}(f g:Fin n→Nat):sumN (fun i=>f i+g i)=sumN f+sumN g:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only[sumN,ih];omega
theorem sum_mul_left {n:Nat}(a:Nat)(f:Fin n→Nat):sumN (fun i=>a*f i)=a*sumN f:=by
  induction n with
  | zero=>simp[sumN]
  | succ n ih=>simp only[sumN,ih,Nat.mul_add]
theorem sum_mul_right {n:Nat}(a:Nat)(f:Fin n→Nat):sumN (fun i=>f i*a)=sumN f*a:=by
  induction n with
  | zero=>simp[sumN]
  | succ n ih=>simp only[sumN,ih,Nat.add_mul]
theorem sum_const {n:Nat}(a:Nat):sumN (fun _:Fin n=>a)=n*a:=by
  induction n with
  | zero=>simp[sumN]
  | succ n ih=>simp only[sumN,ih,Nat.succ_mul];omega
theorem sum_mono {n:Nat}(f g:Fin n→Nat)(h:∀i,f i≤g i):sumN f≤sumN g:=by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    simp only[sumN]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i=>h i.succ))
theorem sum_comm {n m:Nat}(f:Fin n→Fin m→Nat):
    sumN (fun i=>sumN (f i))=sumN (fun j=>sumN (fun i=>f i j)):=by
  induction n with
  | zero=>simp [sumN,sum_const]
  | succ n ih=>simp only[sumN,ih,sum_add]
theorem delta_sum {n:Nat}(c:Fin n):sumN (fun i=>if i=c then 1 else 0)=1:=by
  induction n with
  | zero=>exact Fin.elim0 c
  | succ n ih =>
    by_cases hc:c.val=0
    · have h:c=0:=Fin.ext hc
      subst c
      change (if (0:Fin (n+1))=0 then 1 else 0)+sumN (fun i:Fin n=>if i.succ=0 then 1 else 0)=1
      have hfn:(fun i:Fin n=>if i.succ=0 then 1 else 0)=(fun _:Fin n=>0):=by
        funext i; simp [Fin.succ_ne_zero]
      rw [hfn,sum_const]
      simp
    · let d:Fin n:=⟨c.val-1,by omega⟩
      have e:d.succ=c:=by apply Fin.ext;change c.val-1+1=c.val;omega
      rw [←e]
      have hn:(0:Fin (n+1))≠d.succ:=(Fin.succ_ne_zero d).symm
      simp [sumN,hn,ih]
theorem sq_order (a b:Nat)(h:a*a≤b*b):a≤b:=by
  by_cases h':a≤b
  · exact h'
  · have hb:b<a:=by omega
    have hpos:0<a:=by omega
    have h1:=Nat.mul_lt_mul_of_pos_right hb hpos
    have h2:=Nat.mul_le_mul_left b (by omega: b≤a)
    omega

theorem pair_cross (M u v u' v' e e':Nat)
    (h:e*e≤M*u*v)(h':e'*e'≤M*u'*v'):
    2*e*e'≤M*(u*v'+u'*v) := by
  have hmul:=Nat.mul_le_mul h h'
  have h1: (2*e*e')*(2*e*e')≤4*(M*u*v)*(M*u'*v'):=by
    have hh:=Nat.mul_le_mul_left 4 hmul
    grind
  have h2:4*(M*u*v)*(M*u'*v')≤(M*(u*v'+u'*v))*(M*(u*v'+u'*v)):=by
    have amgm (a b:Nat):4*a*b≤(a+b)*(a+b):=by
      by_cases hab:a≤b
      · obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hab
        have hEq:(a+b)*(a+b)=4*a*b+d*d:=by rw [hd];grind
        omega
      · have hba:b≤a:=by omega
        obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hba
        have hEq:(a+b)*(a+b)=4*a*b+d*d:=by rw [hd];grind
        omega
    have he:=Nat.mul_le_mul_left (M*M) (amgm (u*v') (u'*v))
    grind
  exact sq_order _ _ (Nat.le_trans h1 h2)
theorem cauchy_envelope {n:Nat}(M:Nat)(e u v:Fin n→Nat)
    (h:∀i,e i*e i≤M*u i*v i):
    sumN e*sumN e≤M*sumN u*sumN v := by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>
    let es:=sumN (fun i:Fin n=>e i.succ)
    let us:=sumN (fun i:Fin n=>u i.succ)
    let vs:=sumN (fun i:Fin n=>v i.succ)
    have htail:es*es≤M*us*vs:=ih _ _ _ (fun i=>h i.succ)
    have hhead:=h 0
    have hcross:=pair_cross M (u 0) (v 0) us vs (e 0) es hhead htail
    change (e 0+es)*(e 0+es)≤M*(u 0+us)*(v 0+vs)
    have h1:(e 0+es)*(e 0+es)=e 0*e 0+es*es+2*e 0*es:=by grind
    have h2:M*(u 0+us)*(v 0+vs)=M*u 0*v 0+M*us*vs+M*(u 0*vs+us*v 0):=by grind
    omega

noncomputable def ind (P:Prop):Nat:=by classical exact if P then 1 else 0
theorem ind_le_one (P:Prop):ind P≤1:=by classical unfold ind;split <;> omega
theorem ind_mono (P Q:Prop)(h:P→Q):ind P≤ind Q:=by
  classical
  unfold ind
  split <;> split <;> simp_all

noncomputable def edgeCount {n:Nat}(E:Fin n→Fin n→Prop):Nat:=
  sumN (fun x=>sumN (fun y=>ind (E x y)))
def LeftActive {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m)(x:Fin n)(c:Fin m):Prop:=
  ∃ y,E x y∧col x y=c
def RightActive {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m)(y:Fin n)(c:Fin m):Prop:=
  ∃ x,E x y∧col x y=c
noncomputable def colourE {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m)(c:Fin m):Nat:=
  edgeCount (fun x y=>E x y∧col x y=c)
noncomputable def colourL {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m)(c:Fin m):Nat:=
  sumN (fun x=>ind (LeftActive E col x c))
noncomputable def colourR {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m)(c:Fin m):Nat:=
  sumN (fun y=>ind (RightActive E col y c))
theorem colour_partition {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m):
    sumN (colourE E col)=edgeCount E := by
  classical
  unfold colourE edgeCount
  rw [sum_comm]
  congr 1
  funext x
  rw [sum_comm]
  congr 1
  funext y
  by_cases h:E x y
  · have hfun:(fun c=>ind (E x y∧col x y=c))=(fun c=>if c=col x y then 1 else 0):=by
      funext c
      unfold ind
      by_cases he:c=col x y
      · simp_all
      · have hne:col x y≠c:=Ne.symm he
        simp [h,he,hne]
    rw [hfun,delta_sum,ind,if_pos h]
  · have hfun:(fun c=>ind (E x y∧col x y=c))=(fun _:Fin m=>0):=by
      funext c; simp [ind,h]
    rw [hfun,sum_const]
    simp [ind,h]

theorem colour_rectangle {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m)(c:Fin m):
    colourE E col c≤colourL E col c*colourR E col c := by
  classical
  unfold colourE colourL colourR edgeCount
  have h:=sum_mono (fun x=>sumN (fun y=>ind (E x y∧col x y=c)))
    (fun x=>sumN (fun y=>ind (LeftActive E col x c)*ind (RightActive E col y c))) (by
      intro x
      apply sum_mono
      intro y
      by_cases he:E x y∧col x y=c
      · have hl:LeftActive E col x c:=⟨y,he⟩
        have hr:RightActive E col y c:=⟨x,he⟩
        simp [ind,he,hl,hr]
      · simp [ind,he])
  have he:(fun x=>sumN (fun y=>ind (LeftActive E col x c)*ind (RightActive E col y c)))=
      (fun x=>ind (LeftActive E col x c)*sumN (fun y=>ind (RightActive E col y c))):=by
    funext x;exact sum_mul_left _ _
  rw [he,sum_mul_right] at h
  exact h

theorem colour_count_squared {n m:Nat}(E:Fin n→Fin n→Prop)(col:Fin n→Fin n→Fin m)
    (M L R:Nat)(hm:∀c,colourE E col c≤M)
    (hl:∀x,sumN (fun c=>ind (LeftActive E col x c))≤L)
    (hr:∀y,sumN (fun c=>ind (RightActive E col y c))≤R):
    edgeCount E*edgeCount E≤M*(n*L)*(n*R) := by
  have h:=cauchy_envelope M (colourE E col) (colourL E col) (colourR E col) (by
    intro c
    have hh:=Nat.mul_le_mul (hm c) (colour_rectangle E col c)
    grind)
  rw [colour_partition] at h
  have hL:sumN (colourL E col)≤n*L:=by
    unfold colourL
    rw [sum_comm,←sum_const (n:=n) L]
    exact sum_mono _ _ hl
  have hR:sumN (colourR E col)≤n*R:=by
    unfold colourR
    rw [sum_comm,←sum_const (n:=n) R]
    exact sum_mono _ _ hr
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) hR)

theorem exists_ind_le_sum {n:Nat}(P:Fin n→Prop):
    ind (∃ i,P i)≤sumN (fun i=>ind (P i)) := by
  classical
  by_cases h:∃ i,P i
  · obtain ⟨i,hi⟩:=h
    rw [show ind (∃ j,P j)=1 by simp [ind,show ∃j,P j from ⟨i,hi⟩],←delta_sum i]
    apply sum_mono
    intro j
    by_cases hj:j=i
    · subst j;simp [ind,hi]
    · simp [hj]
  · simp [ind,h]

theorem near_path_bound {n k:Nat}(near:Fin n→Fin k→Prop)(B:Nat)
    (hb:∀i,sumN (fun c=>ind (near c i))≤B):
    sumN (fun c=>ind (∃i,near c i))≤k*B := by
  have h:=sum_mono (fun c=>ind (∃i,near c i)) (fun c=>sumN (fun i=>ind (near c i)))
    (fun c=>exists_ind_le_sum (near c))
  rw [sum_comm] at h
  have h2:=sum_mono (fun i=>sumN (fun c=>ind (near c i))) (fun _:Fin k=>B) hb
  rw [sum_const] at h2
  exact Nat.le_trans h h2

structure Geo (n:Nat) where
  d : Fin n→Fin n→Nat
  symm : ∀x y,d x y=d y x
  diag : ∀x,d x x=0
  triangle : ∀x y z,d x z≤d x y+d y z
  path : (x y:Fin n)→Fin (d x y+1)→Fin n
  start : ∀x y,path x y 0=x
  finish : ∀x y,path x y ⟨d x y,by omega⟩=y
  along : ∀x y i,d x (path x y i)+d (path x y i) y=d x y
  step : ∀x y (i j:Fin (d x y+1)),i.val+1=j.val→d (path x y i) (path x y j)≤1

def Near {n:Nat}(G:Geo n)(x y a:Fin n)(δ:Nat):Prop:=
  ∃i,G.d a (G.path x y i)≤δ

def Witness {n:Nat}(G:Geo n)(x y z:Fin n)(δ:Nat):Prop:=
  ∃i,Near G x z (G.path x y i) δ ∧ Near G y z (G.path x y i) δ

def MinThin {n:Nat}(G:Geo n)(x y z:Fin n)(δ:Nat):Prop:=
  ∃i j k,G.d (G.path x y i) (G.path x z j)≤δ ∧
    G.d (G.path x y i) (G.path y z k)≤δ ∧
    G.d (G.path x z j) (G.path y z k)≤δ

def SlimSide {n:Nat}(G:Geo n)(x y z:Fin n)(δ:Nat):Prop:=
  ∀i,Near G x z (G.path x y i) δ ∨ Near G y z (G.path x y i) δ

theorem min_witness {n:Nat}(G:Geo n)(x y z:Fin n)(δ:Nat)
    (h:MinThin G x y z δ):Witness G x y z δ:=by
  obtain ⟨i,j,k,hj,hk,_⟩:=h
  exact ⟨i,⟨j,hj⟩,⟨k,hk⟩⟩

theorem least_nat (P:Nat→Prop)(h:∃n,P n):∃n,P n∧∀m,P m→n≤m:=by
  obtain ⟨n,hn⟩:=h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h:∃m,m<n∧P m
    · obtain ⟨m,hm,hp⟩:=h
      exact ih m hm hp
    · exact ⟨n,hn,fun m hm=>by by_cases h':n≤m;exact h';exact False.elim (h ⟨m,by omega,hm⟩)⟩

theorem slim_witness {n:Nat}(G:Geo n)(x y z:Fin n)(δ:Nat)
    (h:SlimSide G x y z δ):Witness G x y z (δ+1) := by
  let P:=fun k:Nat=>∃i:Fin (G.d x y+1),i.val=k ∧ Near G y z (G.path x y i) δ
  have hP:∃k,P k:=by
    refine ⟨G.d x y,⟨⟨G.d x y,by omega⟩,rfl,?_⟩⟩
    rw [G.finish]
    exact ⟨0,by rw [G.start,G.diag];omega⟩
  obtain ⟨k,⟨i,hi,hy⟩,hmin⟩:=least_nat P hP
  obtain ⟨j,hj⟩:=hy
  refine ⟨i,?_,⟨j,by omega⟩⟩
  by_cases hk:k=0
  · have h0:i=0:=by apply Fin.ext;change i.val=0;omega
    subst i
    refine ⟨0,?_⟩
    rw [G.start,G.start,G.diag]
    omega
  · let i':Fin (G.d x y+1):=⟨k-1,by have hh:=i.isLt;omega⟩
    have hnot:¬Near G y z (G.path x y i') δ:=by
      intro h'
      have hh:=hmin (k-1) ⟨i',rfl,h'⟩
      omega
    have hx:Near G x z (G.path x y i') δ:=by
      rcases h i' with h'|h'
      · exact h'
      · exact False.elim (hnot h')
    obtain ⟨a,ha⟩:=hx
    have hs:=G.step x y i' i (by change k-1+1=i.val;omega)
    have ht:=G.triangle (G.path x y i) (G.path x y i') (G.path x z a)
    rw [G.symm (G.path x y i) (G.path x y i')] at ht
    exact ⟨a,by omega⟩

noncomputable def ballCount {n:Nat}(G:Geo n)(v:Fin n)(δ:Nat):Nat:=
  sumN (fun w=>ind (G.d v w≤δ))

theorem near_bound {n:Nat}(G:Geo n)(x y:Fin n)(δ B:Nat)
    (hB:∀v,ballCount G v δ≤B):
    sumN (fun a=>ind (Near G x y a δ))≤(G.d x y+1)*B := by
  apply near_path_bound
  intro i
  have hfun:(fun a=>ind (G.d a (G.path x y i)≤δ))=
      (fun a=>ind (G.d (G.path x y i) a≤δ)):=by
    funext a; rw [G.symm a (G.path x y i)]
  rw [hfun]
  exact hB _

def Good {n:Nat}(G:Geo n)(δ D:Nat)(x y z:Fin n):Prop:=
  G.d x y≤D ∧ G.d x z≤D ∧ G.d y z≤D ∧ Witness G x y z δ

noncomputable def witnessColour {n:Nat}(G:Geo n)(δ D:Nat)(z x y:Fin n):Fin n:=by
  classical
  exact if h:Good G δ D x y z then G.path x y (Classical.choose h.2.2.2) else x

theorem witnessColour_mem {n:Nat}(G:Geo n)(δ D:Nat)(z x y:Fin n)
    (h:Good G δ D x y z):
    G.d x (witnessColour G δ D z x y)+G.d (witnessColour G δ D z x y) y≤D∧
    Near G x z (witnessColour G δ D z x y) δ∧Near G y z (witnessColour G δ D z x y) δ := by
  unfold witnessColour
  rw [dif_pos h]
  exact ⟨by rw [G.along];exact h.1,Classical.choose_spec h.2.2.2⟩

noncomputable def geodPairCount {n:Nat}(G:Geo n)(v:Fin n)(D:Nat):Nat:=
  edgeCount (fun x y=>G.d x v+G.d v y≤D)

theorem good_slice_squared {n:Nat}(G:Geo n)(δ D B T:Nat)(z:Fin n)
    (hB:∀v,ballCount G v δ≤B)
    (hT:∀v,geodPairCount G v D≤T):
    edgeCount (fun x y=>Good G δ D x y z)*edgeCount (fun x y=>Good G δ D x y z)
      ≤ T*(n*((D+1)*B))*(n*((D+1)*B)) := by
  let E:=fun x y=>Good G δ D x y z
  let col:=witnessColour G δ D z
  apply colour_count_squared E col T ((D+1)*B) ((D+1)*B)
  · intro c
    have h:=sum_mono (fun x=>sumN (fun y=>ind (E x y∧col x y=c)))
      (fun x=>sumN (fun y=>ind (G.d x c+G.d c y≤D))) (by
        intro x; apply sum_mono; intro y
        apply ind_mono
        rintro ⟨h,he⟩
        have hh:=(witnessColour_mem G δ D z x y h).1
        change witnessColour G δ D z x y=c at he
        rwa [he] at hh)
    exact Nat.le_trans h (hT c)
  · intro x
    by_cases hx:G.d x z≤D
    · have h:=sum_mono (fun c=>ind (LeftActive E col x c)) (fun c=>ind (Near G x z c δ)) (by
        intro c;apply ind_mono
        rintro ⟨y,h,he⟩
        have hh:=(witnessColour_mem G δ D z x y h).2.1
        change witnessColour G δ D z x y=c at he
        rwa [he] at hh)
      exact Nat.le_trans h (Nat.le_trans (near_bound G x z δ B hB) (Nat.mul_le_mul_right _ (by omega)))
    · have hfun:(fun c=>ind (LeftActive E col x c))=(fun _:Fin n=>0):=by
        funext c
        have hn:¬LeftActive E col x c:=by rintro ⟨y,h,_⟩;exact hx h.2.1
        simp [ind,hn]
      rw [hfun,sum_const]
      simp
  · intro y
    by_cases hy:G.d y z≤D
    · have h:=sum_mono (fun c=>ind (RightActive E col y c)) (fun c=>ind (Near G y z c δ)) (by
        intro c;apply ind_mono
        rintro ⟨x,h,he⟩
        have hh:=(witnessColour_mem G δ D z x y h).2.2
        change witnessColour G δ D z x y=c at he
        rwa [he] at hh)
      exact Nat.le_trans h (Nat.le_trans (near_bound G y z δ B hB) (Nat.mul_le_mul_right _ (by omega)))
    · have hfun:(fun c=>ind (RightActive E col y c))=(fun _:Fin n=>0):=by
        funext c
        have hn:¬RightActive E col y c:=by rintro ⟨x,h,_⟩;exact hy h.2.2.1
        simp [ind,hn]
      rw [hfun,sum_const]
      simp

noncomputable def tripleCount {n:Nat}(P:Fin n→Fin n→Fin n→Prop):Nat:=
  sumN (fun z=>edgeCount (fun x y=>P x y z))
noncomputable def farCount {n:Nat}(G:Geo n)(D:Nat):Nat:=
  edgeCount (fun x y=>D<G.d x y)

theorem good_global_squared {n:Nat}(G:Geo n)(δ D B T:Nat)
    (hB:∀v,ballCount G v δ≤B)(hT:∀v,geodPairCount G v D≤T):
    tripleCount (Good G δ D)*tripleCount (Good G δ D)
      ≤ T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) := by
  unfold tripleCount
  have h:=cauchy_envelope T (fun z=>edgeCount (fun x y=>Good G δ D x y z))
    (fun _:Fin n=>n*((D+1)*B)) (fun _:Fin n=>n*((D+1)*B))
    (fun z=>good_slice_squared G δ D B T z hB hT)
  simpa only [sum_const] using h

theorem triple_add {n:Nat}(A B:Fin n→Fin n→Fin n→Nat):
    sumN (fun z=>sumN (fun x=>sumN (fun y=>A x y z+B x y z))) =
    sumN (fun z=>sumN (fun x=>sumN (fun y=>A x y z)))+
    sumN (fun z=>sumN (fun x=>sumN (fun y=>B x y z))) := by
  simp only [sum_add]

theorem triple_first_pair {n:Nat}(P:Fin n→Fin n→Prop):
    tripleCount (fun x y _=>P x y)=n*edgeCount P := by
  unfold tripleCount
  rw [sum_const]
theorem triple_second_pair {n:Nat}(P:Fin n→Fin n→Prop):
    tripleCount (fun x _ z=>P x z)=n*edgeCount P := by
  unfold tripleCount edgeCount
  simp only [sum_const]
  rw [sum_comm]
  have h:(fun x=>sumN (fun z=>n*ind (P x z)))=
      (fun x=>n*sumN (fun z=>ind (P x z))):=by funext x;exact sum_mul_left _ _
  rw [h,sum_mul_left]
theorem triple_third_pair {n:Nat}(P:Fin n→Fin n→Prop):
    tripleCount (fun _ y z=>P y z)=n*edgeCount P := by
  unfold tripleCount edgeCount
  simp only [sum_const,sum_mul_left]
  congr 1
  exact sum_comm (fun z y=>ind (P y z))

theorem triple_mono {n:Nat}(P Q:Fin n→Fin n→Fin n→Prop)
    (h:∀x y z,P x y z→Q x y z):tripleCount P≤tripleCount Q:=by
  apply sum_mono;intro z
  apply sum_mono;intro x
  apply sum_mono;intro y
  exact ind_mono _ _ (h x y z)

theorem thin_count_split {n:Nat}(G:Geo n)(δ D:Nat)(P:Fin n→Fin n→Fin n→Prop)
    (hP:∀x y z,P x y z→Witness G x y z δ):
    tripleCount P≤3*n*farCount G D+tripleCount (Good G δ D) := by
  have h:=sum_mono (fun z=>sumN (fun x=>sumN (fun y=>ind (P x y z))))
    (fun z=>sumN (fun x=>sumN (fun y=>ind (D<G.d x y)+ind (D<G.d x z)+ind (D<G.d y z)+ind (Good G δ D x y z)))) (by
      intro z;apply sum_mono;intro x;apply sum_mono;intro y
      by_cases hp:P x y z
      · classical
        by_cases hxy:D<G.d x y
        · simp [ind,hp,hxy] <;> omega
        · by_cases hxz:D<G.d x z
          · simp [ind,hp,hxz] <;> omega
          · by_cases hyz:D<G.d y z
            · simp [ind,hp,hyz] <;> omega
            · have hg:Good G δ D x y z:=⟨by omega,by omega,by omega,hP x y z hp⟩
              simp [ind,hp,hg] <;> omega
      · simp [ind,hp])
  change tripleCount P≤_ at h
  rw [triple_add,triple_add,triple_add] at h
  change tripleCount P≤tripleCount (fun x y _=>D<G.d x y)+
    tripleCount (fun x _ z=>D<G.d x z)+tripleCount (fun _ y z=>D<G.d y z)+
    tripleCount (Good G δ D) at h
  rw [triple_first_pair,triple_second_pair,triple_third_pair] at h
  unfold farCount
  have he:3*n*edgeCount (fun x y=>D<G.d x y)=
    n*edgeCount (fun x y=>D<G.d x y)+n*edgeCount (fun x y=>D<G.d x y)+n*edgeCount (fun x y=>D<G.d x y):=by grind
  rw [he]
  exact h

theorem thin_count_global_squared {n:Nat}(G:Geo n)(δ D B T:Nat)
    (P:Fin n→Fin n→Fin n→Prop)
    (hP:∀x y z,P x y z→Witness G x y z δ)
    (hB:∀v,ballCount G v δ≤B)(hT:∀v,geodPairCount G v D≤T):
    (tripleCount P-3*n*farCount G D)*(tripleCount P-3*n*farCount G D)
      ≤ T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) := by
  have h:=thin_count_split G δ D P hP
  have hsub:tripleCount P-3*n*farCount G D≤tripleCount (Good G δ D):=by omega
  exact Nat.le_trans (Nat.mul_le_mul hsub hsub) (good_global_squared G δ D B T hB hT)

theorem minsize_global_squared {n:Nat}(G:Geo n)(δ D B T:Nat)
    (hB:∀v,ballCount G v δ≤B)(hT:∀v,geodPairCount G v D≤T):
    let Q:=tripleCount (fun x y z=>MinThin G x y z δ)-3*n*farCount G D
    Q*Q≤T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) :=
  thin_count_global_squared G δ D B T _ (fun x y z=>min_witness G x y z δ) hB hT

theorem slimsize_global_squared {n:Nat}(G:Geo n)(δ D B T:Nat)
    (hB:∀v,ballCount G v (δ+1)≤B)(hT:∀v,geodPairCount G v D≤T):
    let Q:=tripleCount (fun x y z=>SlimSide G x y z δ)-3*n*farCount G D
    Q*Q≤T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) :=
  thin_count_global_squared G (δ+1) D B T _ (fun x y z=>slim_witness G x y z δ) hB hT

noncomputable def sphereCount {n:Nat}(G:Geo n)(v:Fin n)(k:Nat):Nat:=
  sumN (fun w=>ind (G.d v w=k))

theorem range_delta (a R:Nat):
    sumN (fun k:Fin (R+1)=>ind (a=k.val))=ind (a≤R) := by
  classical
  by_cases h:a≤R
  · let c:Fin (R+1):=⟨a,by omega⟩
    have he:(fun k:Fin (R+1)=>ind (a=k.val))=(fun k=>if k=c then 1 else 0):=by
      funext k
      have iff:a=k.val↔k=c:=by
        constructor
        · intro h;apply Fin.ext;exact h.symm
        · intro h;rw [h]
      simp [ind,iff]
    rw [he,delta_sum]
    simp [ind,h]
  · have he:(fun k:Fin (R+1)=>ind (a=k.val))=(fun _:Fin (R+1)=>0):=by
      funext k
      have hn:a≠k.val:=by have hk:=k.isLt;omega
      simp [ind,hn]
    rw [he,sum_const]
    simp [ind,h]

theorem ball_sphere_sum {n:Nat}(G:Geo n)(v:Fin n)(R:Nat):
    ballCount G v R=sumN (fun k:Fin (R+1)=>sphereCount G v k.val) := by
  unfold sphereCount ballCount
  rw [sum_comm]
  congr 1
  funext w
  exact (range_delta (G.d v w) R).symm

theorem ball_sphere_bound {n:Nat}(G:Geo n)(v:Fin n)(R:Nat)(g:Nat→Nat)
    (h:∀k,sphereCount G v k≤g k):
    ballCount G v R≤sumN (fun k:Fin (R+1)=>g k.val) := by
  rw [ball_sphere_sum]
  exact sum_mono _ _ (fun k=>h k.val)

theorem pair_radius_partition (a b R:Nat):
  ind (a+b≤R)=sumN (fun k:Fin (R+1)=>sumN (fun l:Fin (R+1)=>
    ind (a=k.val ∧ b=l.val ∧ k.val+l.val≤R))) := by
  classical
  by_cases h:a+b≤R
  · let ka:Fin (R+1):=⟨a,by omega⟩
    let kb:Fin (R+1):=⟨b,by omega⟩
    have he:(fun k:Fin (R+1)=>sumN (fun l:Fin (R+1)=>
      ind (a=k.val ∧ b=l.val ∧ k.val+l.val≤R)))=
        (fun k=>if k=ka then 1 else 0):=by
      funext k
      by_cases hk:k=ka
      · subst k
        have hf:(fun l:Fin (R+1)=>ind (a=ka.val ∧ b=l.val ∧ ka.val+l.val≤R))=
          (fun l=>if l=kb then 1 else 0):=by
          funext l
          by_cases hl:l=kb
          · subst l
            simp [ind,ka,kb,h]
          · have hn:b≠l.val:=fun he=>hl (Fin.ext he.symm)
            simp [ind,hn,hl]
        rw [hf,delta_sum,if_pos rfl]
      · have hn:a≠k.val:=fun he=>hk (Fin.ext he.symm)
        have hf:(fun l:Fin (R+1)=>ind (a=k.val ∧ b=l.val ∧ k.val+l.val≤R))=
          (fun _:Fin (R+1)=>0):=by funext l;simp [ind,hn]
        rw [hf,sum_const,if_neg hk]
        simp
    rw [he,delta_sum]
    simp [ind,h]
  · have he:(fun k:Fin (R+1)=>sumN (fun l:Fin (R+1)=>
      ind (a=k.val ∧ b=l.val ∧ k.val+l.val≤R)))=(fun _:Fin (R+1)=>0):=by
      funext k
      have hf:(fun l:Fin (R+1)=>ind (a=k.val ∧ b=l.val ∧ k.val+l.val≤R))=
        (fun _:Fin (R+1)=>0):=by
        funext l
        have hn:¬(a=k.val ∧ b=l.val ∧ k.val+l.val≤R):=by omega
        simp [ind,hn]
      rw [hf,sum_const]
      simp
    rw [he,sum_const]
    simp [ind,h]

theorem swap_middle {n m k l:Nat}(f:Fin n→Fin m→Fin k→Fin l→Nat):
  sumN (fun i=>sumN (fun j=>sumN (fun k=>sumN (fun l=>f i j k l)))) =
  sumN (fun k=>sumN (fun l=>sumN (fun i=>sumN (fun j=>f i j k l)))) := by
  calc
    _ = sumN (fun i=>sumN (fun k=>sumN (fun j=>sumN (fun l=>f i j k l)))) := by
      congr 1;funext i;exact sum_comm _
    _ = sumN (fun k=>sumN (fun i=>sumN (fun j=>sumN (fun l=>f i j k l)))) := sum_comm _
    _ = sumN (fun k=>sumN (fun i=>sumN (fun l=>sumN (fun j=>f i j k l)))) := by
      congr 1;funext k;congr 1;funext i;exact sum_comm _
    _ = _ := by congr 1;funext k;exact sum_comm _

theorem pair_sphere_sum {n:Nat}(G:Geo n)(v:Fin n)(D:Nat):
    geodPairCount G v D =
    sumN (fun k:Fin (D+1)=>sumN (fun l:Fin (D+1)=>
      if k.val+l.val≤D then sphereCount G v k.val*sphereCount G v l.val else 0)) := by
  classical
  unfold geodPairCount edgeCount
  have he:(fun x:Fin n=>sumN (fun y=>ind (G.d x v+G.d v y≤D)))=
    (fun x=>sumN (fun y=>sumN (fun k:Fin (D+1)=>sumN (fun l:Fin (D+1)=>
      ind (G.d x v=k.val ∧ G.d v y=l.val ∧ k.val+l.val≤D))))):=by
    funext x;congr 1;funext y;exact pair_radius_partition _ _ _
  rw [he,swap_middle]
  congr 1;funext k;congr 1;funext l
  by_cases h:k.val+l.val≤D
  · rw [if_pos h]
    unfold sphereCount
    have hi:(fun x:Fin n=>sumN (fun y=>ind (G.d x v=k.val ∧ G.d v y=l.val ∧ k.val+l.val≤D)))=
      (fun x=>ind (G.d v x=k.val)*sumN (fun y=>ind (G.d v y=l.val))):=by
      funext x
      have hj:(fun y:Fin n=>ind (G.d x v=k.val ∧ G.d v y=l.val ∧ k.val+l.val≤D))=
        (fun y=>ind (G.d v x=k.val)*ind (G.d v y=l.val)):=by
        funext y
        rw [G.symm x v]
        by_cases hx:G.d v x=k.val <;> by_cases hy:G.d v y=l.val <;> simp [ind,h,hx,hy]
      rw [hj,sum_mul_left]
    rw [hi,sum_mul_right]
  · rw [if_neg h]
    have hi:(fun x:Fin n=>sumN (fun y=>ind (G.d x v=k.val ∧ G.d v y=l.val ∧ k.val+l.val≤D)))=
      (fun _:Fin n=>0):=by
      funext x
      have hj:(fun y:Fin n=>ind (G.d x v=k.val ∧ G.d v y=l.val ∧ k.val+l.val≤D))=
        (fun _:Fin n=>0):=by funext y;simp [ind,h]
      rw [hj,sum_const];simp
    rw [hi,sum_const];simp

theorem pair_sphere_bound {n:Nat}(G:Geo n)(v:Fin n)(D:Nat)(g:Nat→Nat)
    (h:∀k,sphereCount G v k≤g k):
    geodPairCount G v D≤sumN (fun k:Fin (D+1)=>sumN (fun l:Fin (D+1)=>
      if k.val+l.val≤D then g k.val*g l.val else 0)) := by
  rw [pair_sphere_sum]
  apply sum_mono;intro k;apply sum_mono;intro l
  by_cases hk:k.val+l.val≤D
  · simp [hk];exact Nat.mul_le_mul (h _) (h _)
  · simp [hk]

def sphereBallBudget (g:Nat→Nat)(r:Nat):Nat:=
  sumN (fun k:Fin (r+1)=>g k.val)
def spherePairBudget (g:Nat→Nat)(D:Nat):Nat:=
  sumN (fun k:Fin (D+1)=>sumN (fun l:Fin (D+1)=>
    if k.val+l.val≤D then g k.val*g l.val else 0))

theorem minsize_sphere_global {n:Nat}(G:Geo n)(δ D:Nat)(g:Nat→Nat)
    (h:∀v k,sphereCount G v k≤g k):
    let Q:=tripleCount (fun x y z=>MinThin G x y z δ)-3*n*farCount G D
    let B:=sphereBallBudget g δ
    let T:=spherePairBudget g D
    Q*Q≤T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) :=
  minsize_global_squared G δ D _ _
    (fun v=>ball_sphere_bound G v δ g (h v))
    (fun v=>pair_sphere_bound G v D g (h v))

theorem slimsize_sphere_global {n:Nat}(G:Geo n)(δ D:Nat)(g:Nat→Nat)
    (h:∀v k,sphereCount G v k≤g k):
    let Q:=tripleCount (fun x y z=>SlimSide G x y z δ)-3*n*farCount G D
    let B:=sphereBallBudget g (δ+1)
    let T:=spherePairBudget g D
    Q*Q≤T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) :=
  slimsize_global_squared G δ D _ _
    (fun v=>ball_sphere_bound G v (δ+1) g (h v))
    (fun v=>pair_sphere_bound G v D g (h v))

theorem min_thin_mono {n:Nat}(G:Geo n)(x y z:Fin n)(a b:Nat)(hab:a≤b)
    (h:MinThin G x y z a):MinThin G x y z b := by
  obtain ⟨i,j,k,h1,h2,h3⟩:=h
  exact ⟨i,j,k,by omega,by omega,by omega⟩

def FullSlim {n:Nat}(G:Geo n)(x y z:Fin n)(δ:Nat):Prop:=
  SlimSide G x y z δ ∧
  (∀i,Near G x y (G.path x z i) δ∨Near G y z (G.path x z i) δ) ∧
  (∀i,Near G x y (G.path y z i) δ∨Near G x z (G.path y z i) δ)

theorem near_mono {n:Nat}(G:Geo n)(x y a:Fin n)(d e:Nat)(hde:d≤e)
    (h:Near G x y a d):Near G x y a e := by
  obtain ⟨i,hi⟩:=h
  exact ⟨i,by omega⟩

theorem slim_mono {n:Nat}(G:Geo n)(x y z:Fin n)(a b:Nat)(hab:a≤b)
    (h:FullSlim G x y z a):FullSlim G x y z b := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases h.1 i with h|h
    · exact Or.inl (near_mono G _ _ _ _ _ hab h)
    · exact Or.inr (near_mono G _ _ _ _ _ hab h)
  · intro i
    rcases h.2.1 i with h|h
    · exact Or.inl (near_mono G _ _ _ _ _ hab h)
    · exact Or.inr (near_mono G _ _ _ _ _ hab h)
  · intro i
    rcases h.2.2 i with h|h
    · exact Or.inl (near_mono G _ _ _ _ _ hab h)
    · exact Or.inr (near_mono G _ _ _ _ _ hab h)

theorem minimum_exists {n:Nat}(G:Geo n)(x y z:Fin n):
    ∃δ,MinThin G x y z δ := by
  refine ⟨G.d x y,0,0,0,?_⟩
  rw [G.start,G.start,G.start,G.diag]
  omega

theorem near_start {n:Nat}(G:Geo n)(x y a:Fin n)(δ:Nat)(h:G.d a x≤δ):
    Near G x y a δ := ⟨0,by rwa [G.start]⟩

theorem near_finish {n:Nat}(G:Geo n)(x y a:Fin n)(δ:Nat)(h:G.d a y≤δ):
    Near G x y a δ := ⟨⟨G.d x y,by omega⟩,by rwa [G.finish]⟩

theorem side_half {n:Nat}(G:Geo n)(x y:Fin n)(i:Fin (G.d x y+1))(D:Nat)(h:G.d x y≤D):
    G.d (G.path x y i) x≤D/2∨G.d (G.path x y i) y≤D/2 := by
  have ha:=G.along x y i
  rw [G.symm x (G.path x y i)] at ha
  omega

theorem fully_slim_half {n:Nat}(G:Geo n)(x y z:Fin n)(D:Nat)
    (hxy:G.d x y≤D)(hxz:G.d x z≤D)(hyz:G.d y z≤D):
    FullSlim G x y z (D/2) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases side_half G x y i D hxy with h|h
    · exact Or.inl (near_start G x z _ _ h)
    · exact Or.inr (near_start G y z _ _ h)
  · intro i
    rcases side_half G x z i D hxz with h|h
    · exact Or.inl (near_start G x y _ _ h)
    · exact Or.inr (near_finish G y z _ _ h)
  · intro i
    rcases side_half G y z i D hyz with h|h
    · exact Or.inl (near_finish G x y _ _ h)
    · exact Or.inr (near_finish G x z _ _ h)

theorem slim_exists {n:Nat}(G:Geo n)(x y z:Fin n):∃δ,FullSlim G x y z δ := by
  let D:=G.d x y+G.d x z+G.d y z
  exact ⟨D/2,fully_slim_half G x y z D (by unfold D;omega) (by unfold D;omega) (by unfold D;omega)⟩

noncomputable def minsize {n:Nat}(G:Geo n)(x y z:Fin n):Nat:=
  Classical.choose (least_nat (MinThin G x y z) (minimum_exists G x y z))
noncomputable def slimsize {n:Nat}(G:Geo n)(x y z:Fin n):Nat:=
  Classical.choose (least_nat (FullSlim G x y z) (slim_exists G x y z))

theorem minsize_iff {n:Nat}(G:Geo n)(x y z:Fin n)(d:Nat):
    minsize G x y z≤d ↔ MinThin G x y z d := by
  have h:=Classical.choose_spec (least_nat (MinThin G x y z) (minimum_exists G x y z))
  change MinThin G x y z (minsize G x y z) ∧ ∀d,MinThin G x y z d→minsize G x y z≤d at h
  exact ⟨fun ha=>min_thin_mono G x y z _ _ ha h.1,h.2 d⟩

theorem slimsize_iff {n:Nat}(G:Geo n)(x y z:Fin n)(d:Nat):
    slimsize G x y z≤d ↔ FullSlim G x y z d := by
  have h:=Classical.choose_spec (least_nat (FullSlim G x y z) (slim_exists G x y z))
  change FullSlim G x y z (slimsize G x y z) ∧ ∀d,FullSlim G x y z d→slimsize G x y z≤d at h
  exact ⟨fun ha=>slim_mono G x y z _ _ ha h.1,h.2 d⟩

theorem actual_minsize_squared {n:Nat}(G:Geo n)(δ D:Nat)(g:Nat→Nat)
    (h:∀v k,sphereCount G v k≤g k):
    let Q:=tripleCount (fun x y z=>minsize G x y z≤δ)-3*n*farCount G D
    let B:=sphereBallBudget g δ
    let T:=spherePairBudget g D
    Q*Q≤T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) := by
  have he:(fun x y z=>minsize G x y z≤δ)=(fun x y z=>MinThin G x y z δ):=by
    funext x y z
    exact propext (minsize_iff G x y z δ)
  rw [he]
  exact minsize_sphere_global G δ D g h

theorem actual_slimsize_squared {n:Nat}(G:Geo n)(δ D:Nat)(g:Nat→Nat)
    (h:∀v k,sphereCount G v k≤g k):
    let Q:=tripleCount (fun x y z=>slimsize G x y z≤δ)-3*n*farCount G D
    let B:=sphereBallBudget g (δ+1)
    let T:=spherePairBudget g D
    Q*Q≤T*(n*(n*((D+1)*B)))*(n*(n*((D+1)*B))) := by
  have ht:tripleCount (fun x y z=>slimsize G x y z≤δ)≤tripleCount (fun x y z=>SlimSide G x y z δ):=
    triple_mono _ _ (fun x y z hz=>((slimsize_iff G x y z δ).mp hz).1)
  have hsub:tripleCount (fun x y z=>slimsize G x y z≤δ)-3*n*farCount G D≤
    tripleCount (fun x y z=>SlimSide G x y z δ)-3*n*farCount G D:=by omega
  exact Nat.le_trans (Nat.mul_le_mul hsub hsub) (slimsize_sphere_global G δ D g h)

def tripleSum {n:Nat}(f:Fin n→Fin n→Fin n→Nat):Nat:=
  sumN (fun z=>sumN (fun x=>sumN (fun y=>f x y z)))
theorem triple_sum_add {n:Nat}(f g:Fin n→Fin n→Fin n→Nat):
    tripleSum (fun x y z=>f x y z+g x y z)=tripleSum f+tripleSum g := by
  unfold tripleSum
  exact triple_add f g
theorem triple_sum_mono {n:Nat}(f g:Fin n→Fin n→Fin n→Nat)(h:∀x y z,f x y z≤g x y z):
    tripleSum f≤tripleSum g := by
  apply sum_mono;intro z;apply sum_mono;intro x;apply sum_mono;intro y;exact h x y z
theorem triple_sum_scale {n:Nat}(a:Nat)(f:Fin n→Fin n→Fin n→Nat):
    tripleSum (fun x y z=>a*f x y z)=a*tripleSum f := by
  unfold tripleSum
  simp only [sum_mul_left]
theorem triple_sum_const {n:Nat}(a:Nat):tripleSum (fun _ _ _:Fin n=>a)=n*(n*(n*a)) := by
  unfold tripleSum
  simp [sum_const]

theorem mean_lower_count {n:Nat}(f:Fin n→Fin n→Fin n→Nat)(δ:Nat):
    (δ+1)*(n*n*n)≤tripleSum f+(δ+1)*tripleCount (fun x y z=>f x y z≤δ) := by
  have h:=triple_sum_mono (fun _ _ _:Fin n=>δ+1)
    (fun x y z=>f x y z+(δ+1)*ind (f x y z≤δ)) (by
      intro x y z
      classical
      by_cases h:f x y z≤δ
      · simp [ind,h]
      · simp [ind,h];omega)
  rw [triple_sum_const,triple_sum_add,triple_sum_scale] at h
  change n*(n*(n*(δ+1)))≤tripleSum f+(δ+1)*tripleCount (fun x y z=>f x y z≤δ) at h
  grind

theorem sqrt_upper_count (a b r T K:Nat)(h:(a-b)*(a-b)≤T*K*K)(ht:T≤r*r):
    a≤b+r*K := by
  have h2:=Nat.mul_le_mul_right (K*K) ht
  have h3:(a-b)*(a-b)≤(r*K)*(r*K):=by
    have hEq:T*(K*K)=T*K*K:=by grind
    have hEq':r*r*(K*K)=(r*K)*(r*K):=by grind
    rw [hEq,hEq'] at h2
    exact Nat.le_trans h h2
  have h4:=sq_order _ _ h3
  omega

theorem minsize_mean_lower {n:Nat}(G:Geo n)(δ D:Nat)(g:Nat→Nat)(r:Nat)
    (h:∀v k,sphereCount G v k≤g k)(hr:spherePairBudget g D≤r*r):
    (δ+1)*(n*n*n)≤tripleSum (minsize G)+(δ+1)*
      (3*n*farCount G D+r*(n*(n*((D+1)*sphereBallBudget g δ)))) := by
  have hs:=actual_minsize_squared G δ D g h
  have hc:=sqrt_upper_count _ _ r _ _ hs hr
  have hm:=mean_lower_count (minsize G) δ
  exact Nat.le_trans hm (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)

theorem slimsize_mean_lower {n:Nat}(G:Geo n)(δ D:Nat)(g:Nat→Nat)(r:Nat)
    (h:∀v k,sphereCount G v k≤g k)(hr:spherePairBudget g D≤r*r):
    (δ+1)*(n*n*n)≤tripleSum (slimsize G)+(δ+1)*
      (3*n*farCount G D+r*(n*(n*((D+1)*sphereBallBudget g (δ+1))))) := by
  have hs:=actual_slimsize_squared G δ D g h
  have hc:=sqrt_upper_count _ _ r _ _ hs hr
  have hm:=mean_lower_count (slimsize G) δ
  exact Nat.le_trans hm (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)

theorem slimsize_mean_upper {n:Nat}(G:Geo n)(D H:Nat)
    (hH:∀x y,G.d x y≤H):
    2*tripleSum (slimsize G)≤D*(n*n*n)+H*(3*n*farCount G D) := by
  have h:=triple_sum_mono (fun x y z=>2*slimsize G x y z)
    (fun x y z=>D+H*(ind (D<G.d x y)+ind (D<G.d x z)+ind (D<G.d y z))) (by
      intro x y z
      classical
      by_cases hxy:G.d x y≤D
      · by_cases hxz:G.d x z≤D
        · by_cases hyz:G.d y z≤D
          · have hs:slimsize G x y z≤D/2:=(slimsize_iff G x y z _).mpr (fully_slim_half G x y z D hxy hxz hyz)
            omega
          · have hs:slimsize G x y z≤H/2:=(slimsize_iff G x y z _).mpr (fully_slim_half G x y z H (hH x y) (hH x z) (hH y z))
            have hh:1≤ind (D<G.d x y)+ind (D<G.d x z)+ind (D<G.d y z):=by
              have h':D<G.d y z:=by omega
              simp [ind,h'] <;> omega
            have hm:=Nat.mul_le_mul_left H hh
            omega
        · have hs:slimsize G x y z≤H/2:=(slimsize_iff G x y z _).mpr (fully_slim_half G x y z H (hH x y) (hH x z) (hH y z))
          have hh:1≤ind (D<G.d x y)+ind (D<G.d x z)+ind (D<G.d y z):=by
            have h':D<G.d x z:=by omega
            simp [ind,h'] <;> omega
          have hm:=Nat.mul_le_mul_left H hh
          omega
      · have hs:slimsize G x y z≤H/2:=(slimsize_iff G x y z _).mpr (fully_slim_half G x y z H (hH x y) (hH x z) (hH y z))
        have hh:1≤ind (D<G.d x y)+ind (D<G.d x z)+ind (D<G.d y z):=by
          have h':D<G.d x y:=by omega
          simp [ind,h'] <;> omega
        have hm:=Nat.mul_le_mul_left H hh
        omega)
  rw [triple_sum_scale,triple_sum_add,triple_sum_const,triple_sum_scale,triple_sum_add,triple_sum_add] at h
  change 2*tripleSum (slimsize G)≤n*(n*(n*D))+H*(
    tripleCount (fun x y _=>D<G.d x y)+
    tripleCount (fun x _ z=>D<G.d x z)+
    tripleCount (fun _ y z=>D<G.d y z)) at h
  rw [triple_first_pair,triple_second_pair,triple_third_pair] at h
  unfold farCount
  grind

#print axioms minsize_mean_lower
#print axioms slimsize_mean_lower
#print axioms slimsize_mean_upper
#print axioms actual_minsize_squared
#print axioms actual_slimsize_squared
#print axioms fully_slim_half
#print axioms minsize_sphere_global
#print axioms slimsize_sphere_global
#print axioms pair_sphere_bound
#print axioms ball_sphere_bound
#print axioms minsize_global_squared
#print axioms slimsize_global_squared
#print axioms good_slice_squared
#print axioms slim_witness
#print axioms colour_count_squared
end GilbertColour

