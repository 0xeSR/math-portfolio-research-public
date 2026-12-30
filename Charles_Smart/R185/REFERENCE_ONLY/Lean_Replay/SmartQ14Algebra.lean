import Std
namespace SmartQ14Algebra
open Lean.Grind
variable {K:Type} [Field K]
local instance : NatCast K := Semiring.natCast
def D (a:K) (f:Nat→K) : Nat→K := fun j=>f (j+1)-a*f j
def iterD (a:K) : Nat→(Nat→K)→(Nat→K)
  | 0,f=>f
  | n+1,f=>D a (iterD a n f)
theorem D_add (a:K) (f g:Nat→K) : D a (fun j=>f j+g j)=(fun j=>D a f j+D a g j) := by
  funext j;unfold D;grind
theorem D_scale (a b:K) (f:Nat→K) : D a (fun j=>b*f j)=(fun j=>b*D a f j) := by
  funext j;unfold D;grind
theorem D_zero (a:K):D a (fun _=>0)=fun _=>0 := by funext j;unfold D;grind
theorem D_comm (a b:K) (f:Nat→K):D a (D b f)=D b (D a f) := by funext j;unfold D;grind
theorem D_iter_comm (a b:K) (n:Nat) (f:Nat→K):D a (iterD b n f)=iterD b n (D a f) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iterD];rw [D_comm,ih]
theorem iter_comm (a b:K) (n m:Nat) (f:Nat→K):iterD a n (iterD b m f)=iterD b m (iterD a n f) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iterD];rw [ih,D_iter_comm]
theorem iter_add (a:K) (n:Nat) (f g:Nat→K):
    iterD a n (fun j=>f j+g j)=(fun j=>iterD a n f j+iterD a n g j) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iterD];rw [ih,D_add]
theorem iter_scale (a b:K) (n:Nat) (f:Nat→K):
    iterD a n (fun j=>b*f j)=(fun j=>b*iterD a n f j) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iterD];rw [ih,D_scale]
theorem iter_zero (a:K) (n:Nat):iterD a n (fun _=>0)=fun _=>0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [iterD,ih,D_zero]
theorem iter_step_right (a:K) (n:Nat) (f:Nat→K):iterD a (n+1) f=iterD a n (D a f) := by
  rw [iterD,D_iter_comm]
theorem iter_eigen (a b:K) (n:Nat) (f:Nat→K) (h:D b f=fun _=>0):
    iterD a n f=(fun j=>(b-a)^n*f j) := by
  induction n with
  | zero=>funext j;unfold iterD;grind
  | succ n ih=>
    rw [iterD,ih,D_scale]
    funext j
    have hh:=congrFun h j
    unfold D at hh ⊢
    rw [Semiring.pow_succ]
    grind
theorem pow_nonzero (x:K) (h:x≠0) (n:Nat):(x^n:K)≠0 := by
  induction n with
  | zero=>rw [Semiring.pow_zero];exact Ne.symm Field.zero_ne_one
  | succ n ih=>rw [Semiring.pow_succ];grind
theorem disjoint_kernel_one (a b:K) (hab:a≠b) (n:Nat) (f:Nat→K)
    (ha:iterD a n f=fun _=>0) (hb:D b f=fun _=>0):f=fun _=>0 := by
  have he:=iter_eigen a b n f hb
  rw [ha] at he
  have hne:b-a≠0 := by grind
  have hp:=pow_nonzero _ hne n
  funext j
  have hh:=congrFun he j
  grind
theorem disjoint_kernel (a b:K) (hab:a≠b) (n m:Nat) (f:Nat→K)
    (ha:iterD a n f=fun _=>0) (hb:iterD b m f=fun _=>0):f=fun _=>0 := by
  induction m generalizing f with
  | zero=>exact hb
  | succ m ih=>
    have hf:iterD a n (D b f)=fun _=>0 := by rw [←D_iter_comm,ha,D_zero]
    have hg:iterD b m (D b f)=fun _=>0 := by rw [←iter_step_right];exact hb
    have hh:=ih (D b f) hf hg
    exact disjoint_kernel_one a b hab n f ha hh

structure Term (K:Type) where
  a:K
  n:Nat
  f:Nat→K
def total (L:List (Term K)) (j:Nat) : K := (L.map (fun t=>t.f j)).sum
def valid (L:List (Term K)) : Prop :=
  (L.map Term.a).Nodup ∧ ∀ t∈L,iterD t.a t.n t.f=fun _=>0
def transform (a:K) (n:Nat) (t:Term K) : Term K := ⟨t.a,t.n,iterD a n t.f⟩
theorem total_cons (t:Term K) (L:List (Term K)) :
    total (t::L)=(fun j=>t.f j+total L j) := rfl
theorem total_transform (a:K) (n:Nat) (L:List (Term K)):
    total (L.map (transform a n))=iterD a n (total L) := by
  induction L with
  | nil=>
    change (fun _=>0)=iterD a n (fun _=>0)
    rw [iter_zero]
  | cons t L ih=>
    rw [List.map_cons,total_cons,total_cons,iter_add,ih]
    rfl
theorem valid_transform (a:K) (n:Nat) (L:List (Term K)) (h:valid L):valid (L.map (transform a n)) := by
  constructor
  · simpa [List.map_map,transform,Function.comp_def] using h.1
  · intro t ht
    obtain ⟨t',ht',rfl⟩:=List.mem_map.mp ht
    change iterD t'.a t'.n (iterD a n t'.f)=(fun _=>0)
    rw [iter_comm,h.2 t' ht',iter_zero]

theorem independent_aux (N:Nat) :
    ∀ L:List (Term K),L.length=N→valid L→total L= (fun _=>0)→∀t∈L,t.f=fun _=>0 := by
  induction N using Nat.strongRecOn with
  | ind N ih=>
    intro L hlen h hz
    cases L with
    | nil=>intro t ht;simp at ht
    | cons t L=>
      have hnd:=List.nodup_cons.mp h.1
      have hv:valid L := ⟨hnd.2,fun x hx=>h.2 x (by simp [hx])⟩
      have ht:=h.2 t (by simp)
      have hL:total (L.map (transform t.a t.n))=fun _=>0 := by
        have hh:=congrArg (iterD t.a t.n) hz
        rw [total_cons,iter_add,ht,iter_zero] at hh
        rw [total_transform]
        funext j
        have hhh:=congrFun hh j
        grind
      have hs:L.length<N := by simp at hlen;omega
      have htform:=ih L.length hs (L.map (transform t.a t.n)) (by simp) (valid_transform t.a t.n L hv) hL
      have hzL:∀x∈L,x.f=fun _=>0 := by
        intro x hx
        have htx:=htform (transform t.a t.n x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
        have hne:t.a≠x.a := by
          intro he
          apply hnd.1
          exact List.mem_map.mpr ⟨x,hx,he.symm⟩
        exact disjoint_kernel t.a x.a hne t.n x.n x.f htx (hv.2 x hx)
      have hall:total L=fun _=>0 := by
        funext j
        unfold total
        have hmap:(L.map (fun x=>x.f j))=(L.map (fun _=>(0:K))) := by
          apply List.map_inj_left.mpr
          intro x hx
          exact congrFun (hzL x hx) j
        rw [hmap]
        clear hmap hzL htform hL ht hv hnd h hz hs hlen ih
        induction L with
        | nil=>rfl
        | cons x L ih=>simp only [List.map_cons,List.sum_cons,ih];grind
      have htz:t.f=fun _=>0 := by
        funext j
        have hh:=congrFun hz j
        rw [total_cons,hall] at hh
        grind
      intro x hx
      rcases List.mem_cons.mp hx with he|he
      · subst x;exact htz
      · exact hzL x he
theorem independent_exponential_polynomial (L:List (Term K)) (h:valid L) (hz:total L=fun _=>0):
    ∀t∈L,t.f=fun _=>0 := independent_aux L.length L rfl h hz

def X (f:Nat→K) : Nat→K := fun j=>((j:K)+1)*f j
def shift (f:Nat→K) : Nat→K := fun j=>f (j+1)
theorem D_shift (a:K) (f:Nat→K):D a (shift f)=shift (D a f) := by funext j;rfl
theorem D_X (f:Nat→K):D 1 (X f)=(fun j=>X (D 1 f) j+shift f j) := by
  funext j
  unfold D X shift
  rw [Semiring.natCast_succ]
  grind
theorem iter_X (n:Nat) (f:Nat→K):
    iterD 1 (n+1) (X f)=(fun j=>X (iterD 1 (n+1) f) j+((n+1:Nat):K)*shift (iterD 1 n f) j) := by
  induction n with
  | zero=>
    rw [show iterD (1:K) 1 (X f)=D 1 (X f) by rfl,D_X]
    funext j
    change X (D 1 f) j+shift f j=X (D 1 f) j+((1:Nat):K)*shift f j
    grind
  | succ n ih=>
    rw [iterD,ih,D_add,D_X,D_scale,D_shift]
    funext j
    change X (D 1 (iterD 1 (n+1) f)) j+shift (iterD 1 (n+1) f) j+
      ((n+1:Nat):K)*shift (D 1 (iterD 1 n f)) j =
      X (D 1 (iterD 1 (n+1) f)) j+((n+1+1:Nat):K)*shift (iterD 1 (n+1) f) j
    rw [Semiring.natCast_succ]
    change _ = _
    have hh:shift (D 1 (iterD 1 n f)) j=shift (iterD 1 (n+1) f) j:=rfl
    rw [hh]
    grind
def monomial : (n:Nat)→Nat→K
  | 0,_=>1
  | n+1,j=>X (monomial n) j
def factorialK : Nat→K
  | 0=>1
  | n+1=>((n+1:Nat):K)*factorialK n
theorem diff_monomial (n:Nat):
    iterD (1:K) n (monomial (K:=K) n)=(fun _=>factorialK (K:=K) n) :=
  by
    induction n with
    | zero=>rfl
    | succ n ih=>
      -- simultaneously need annihilation of previous monomial
      have hkill:iterD (1:K) (n+1) (monomial (K:=K) n)=fun _=>0 := by
        rw [iterD,ih]
        funext j
        unfold D
        grind
      change iterD 1 (n+1) (X (monomial n))=(fun _=>factorialK (n+1))
      rw [iter_X,hkill,ih]
      funext j
      change ((j:K)+1)*0+((n+1:Nat):K)*factorialK n=((n+1:Nat):K)*factorialK n
      grind
theorem monomial_kills (n:Nat):
    iterD (1:K) (n+1) (monomial (K:=K) n)=fun _=>0 := by
  rw [iterD,diff_monomial]
  funext j;unfold D;grind
theorem monomial_eval (n j:Nat) : monomial (K:=K) n j=((j:K)+1)^n := by
  induction n with
  | zero=>rw [monomial,Semiring.pow_zero]
  | succ n ih=>rw [monomial,X,ih,Semiring.pow_succ];grind
theorem iter_more_zero (a:K) (n m:Nat) (f:Nat→K) (h:n≤m) (hz:iterD a n f=fun _=>0):
    iterD a m f=fun _=>0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero=>exact hz
  | succ k ih=>rw [Nat.add_succ,iterD,ih,D_zero]

def polySeq : List K→Nat→K
  | [],_=>0
  | c::cs,j=>c*monomial cs.length j+polySeq cs j
theorem poly_kills (cs:List K):iterD (1:K) cs.length (polySeq cs)=fun _=>0 := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>
    change iterD 1 (cs.length+1) (fun j=>c*monomial cs.length j+polySeq cs j)=_
    rw [iter_add,iter_scale,monomial_kills,iterD,ih,D_zero]
    funext j;grind
theorem factorial_nonzero (hchar:∀n:Nat,0<n→(n:K)≠0) (n:Nat):factorialK (K:=K) n≠0 := by
  induction n with
  | zero=>exact Ne.symm Field.zero_ne_one
  | succ n ih=>
    change ((n+1:Nat):K)*factorialK n≠0
    have h:=hchar (n+1) (by omega)
    grind
theorem polynomial_zero (hchar:∀n:Nat,0<n→(n:K)≠0) (cs:List K) (h:polySeq cs=fun _=>0):
    ∀c∈cs,c=0 := by
  induction cs with
  | nil=>intro c hc;simp at hc
  | cons c cs ih=>
    have hh:=congrArg (iterD (1:K) cs.length) h
    change iterD 1 cs.length (fun j=>c*monomial cs.length j+polySeq cs j)=_ at hh
    rw [iter_add,iter_scale,diff_monomial,poly_kills,iter_zero] at hh
    have h0:=congrFun hh 0
    have hfac:=factorial_nonzero hchar cs.length
    have hc:c=0 := by grind
    have ht:polySeq cs=fun _=>0 := by
      funext j
      have hj:=congrFun h j
      change c*monomial cs.length j+polySeq cs j=0 at hj
      grind
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · exact he.trans hc
    · exact ih ht x he
def expSeq (a:K) (f:Nat→K):Nat→K:=fun j=>a^j*f j
theorem D_exp (a:K) (f:Nat→K):
    D a (expSeq a f)=expSeq a (fun j=>a*D 1 f j) := by
  funext j
  unfold D expSeq
  rw [Semiring.pow_succ]
  grind
theorem iter_exp (a:K) (n:Nat) (f:Nat→K):
    iterD a n (expSeq a f)=expSeq a (fun j=>a^n*iterD 1 n f j) := by
  induction n with
  | zero=>funext j;change a^j*f j=a^j*(a^0*f j);rw [Semiring.pow_zero];grind
  | succ n ih=>
    rw [iterD,ih,D_exp,D_scale]
    funext j
    change a^j*(a*(a^n*D 1 (iterD 1 n f) j))=a^j*(a^(n+1)*D 1 (iterD 1 n f) j)
    rw [Semiring.pow_succ]
    grind
theorem exp_poly_kills (a:K) (cs:List K):
    iterD a cs.length (expSeq a (polySeq cs))=fun _=>0 := by
  rw [iter_exp,poly_kills]
  funext j;unfold expSeq;grind
structure PolyTerm (K:Type) where
  a:K
  cs:List K
def asTerm (t:PolyTerm K):Term K := ⟨t.a,t.cs.length,expSeq t.a (polySeq t.cs)⟩
theorem exponential_poly_independent (hchar:∀n:Nat,0<n→(n:K)≠0) (L:List (PolyTerm K))
    (hnd:(L.map PolyTerm.a).Nodup) (hne:∀t∈L,t.a≠0)
    (hz:∀j,(L.map (fun t=>expSeq t.a (polySeq t.cs) j)).sum=0):
    ∀ t∈L,∀c∈t.cs,c=0 := by
  have hv:valid (L.map asTerm) := by
    constructor
    · simpa [List.map_map,asTerm,Function.comp_def] using hnd
    · intro t ht
      obtain ⟨t',ht',rfl⟩:=List.mem_map.mp ht
      exact exp_poly_kills _ _
  have ht:total (L.map asTerm)=fun _=>0 := by
    funext j
    unfold total
    rw [List.map_map]
    exact hz j
  intro t ht'
  have hh:=independent_exponential_polynomial _ hv ht (asTerm t) (List.mem_map.mpr ⟨t,ht',rfl⟩)
  apply polynomial_zero hchar
  funext j
  have hj:=congrFun hh j
  change t.a^j*polySeq t.cs j=0 at hj
  have hpow:=pow_nonzero t.a (hne t ht') j
  grind

theorem pow_mul (a:K) (d j:Nat): (a^d)^j=a^(d*j) := by
  induction j with
  | zero=>rw [Semiring.pow_zero,Nat.mul_zero,Semiring.pow_zero]
  | succ j ih=>rw [Semiring.pow_succ,Nat.mul_succ,Semiring.pow_add,ih]
theorem pow_pow (a:K) (d j:Nat): (a^d)^j=(a^j)^d := by
  rw [pow_mul,pow_mul,Nat.mul_comm] 
theorem nat_cast_pow (n d:Nat): ((n^d:Nat):K) = (n:K)^d := by
  induction d with
  | zero=>rw [Nat.pow_zero,Semiring.pow_zero];exact (Semiring.ofNat_eq_natCast 1).symm
  | succ d ih=>rw [Nat.pow_succ,Semiring.natCast_mul,ih,Semiring.pow_succ]
theorem inv_pow_nonzero (hchar:∀n:Nat,0<n→(n:K)≠0) (d:Nat):((1:K)/3)^d≠0 := by
  have h3:(3:K)≠0 := by
    rw [Semiring.ofNat_eq_natCast]
    exact hchar 3 (by decide)
  have hh:(1:K)/3≠0 := by grind
  exact pow_nonzero _ hh d
theorem inv_pow_inj (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (d e:Nat)
    (h:((1:K)/3)^d=((1:K)/3)^e):d=e := by
  have h3:(3:K)≠0 := by
    intro hz
    have hh:=hfaith 3 0 (by rw [←Semiring.ofNat_eq_natCast,Semiring.natCast_zero];exact hz)
    omega
  have hp:(∀n:Nat,((1:K)/3)^n*(3:K)^n=1) := by
    intro n
    induction n with
    | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];grind
    | succ n ih=>rw [Semiring.pow_succ,Semiring.pow_succ];grind
  have hd:=hp d
  have he:=hp e
  rw [h] at hd
  have hh:(3:K)^d=(3:K)^e := by grind
  rw [Semiring.ofNat_eq_natCast,←nat_cast_pow 3 d,←nat_cast_pow 3 e] at hh
  have hn:=hfaith _ _ hh
  by_cases hde:d=e
  · exact hde
  · rcases Nat.lt_or_gt_of_ne hde with hl|hl
    · have := Nat.pow_lt_pow_right (a:=3) (by decide) hl;omega
    · have := Nat.pow_lt_pow_right (a:=3) (by decide) hl;omega
structure Hom (K:Type) where
  d:Nat
  cs:List K
def evalHom (d:Nat) (cs:List K) (x y:K):K := match cs with
  | []=>0
  | c::cs=>c*x^cs.length*y^(d-cs.length)+evalHom d cs x y
def evalPoly (L:List (Hom K)) (x y:K):K := (L.map (fun t=>evalHom t.d t.cs x y)).sum
def homAsTerm (t:Hom K):PolyTerm K:=⟨((1:K)/3)^t.d,t.cs⟩
theorem evalHom_scale (d:Nat) (cs:List K) (h:cs.length≤d+1) (j:Nat) (s:K):
    evalHom d cs (((j:K)+1)*s) s=s^d*polySeq cs j := by
  induction cs with
  | nil=>change 0=s^d*0;grind
  | cons c cs ih=>
    have hh:cs.length≤d:=by simp at h;omega
    have ht:cs.length≤d+1:=by omega
    change c*(((j:K)+1)*s)^cs.length*s^(d-cs.length)+evalHom d cs (((j:K)+1)*s) s =
      s^d*(c*monomial cs.length j+polySeq cs j)
    rw [CommSemiring.mul_pow,ih ht,monomial_eval]
    have hpow:s^cs.length*s^(d-cs.length)=s^d := by
      rw [←Semiring.pow_add];congr 1;omega
    grind
theorem evalHom_at_point (t:Hom K) (h:t.cs.length≤t.d+1) (j:Nat):
    evalHom t.d t.cs (((j:K)+1)*((1:K)/3)^j) (((1:K)/3)^j)=
    expSeq (homAsTerm t).a (polySeq (homAsTerm t).cs) j := by
  rw [evalHom_scale t.d t.cs h j]
  unfold expSeq homAsTerm
  rw [pow_pow]
theorem zero_at_fractal_points (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (L:List (Hom K))
    (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (hz:∀j:Nat,evalPoly L (((j:K)+1)*((1:K)/3)^j) (((1:K)/3)^j)=0):
    ∀t∈L,∀c∈t.cs,c=0 := by
  have hchar:∀n:Nat,0<n→(n:K)≠0 := by
    intro n hn hh
    have h0:n=0:=hfaith n 0 (by rw [Semiring.natCast_zero];exact hh)
    omega
  have hnd:((L.map homAsTerm).map PolyTerm.a).Nodup := by
    rw [List.map_map]
    have hmap:(L.map (PolyTerm.a ∘ homAsTerm))=((L.map Hom.d).map (fun d=>((1:K)/3)^d)):=by rw [List.map_map];rfl
    rw [hmap]
    exact List.Pairwise.map _ (fun a b hab he=>hab (inv_pow_inj hfaith a b he)) hd
  have hne:∀t∈L.map homAsTerm,t.a≠0 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ht
    exact inv_pow_nonzero hchar _
  have hz':∀j,((L.map homAsTerm).map (fun t=>expSeq t.a (polySeq t.cs) j)).sum=0 := by
    intro j
    rw [List.map_map]
    have hh:(L.map ((fun t=>expSeq t.a (polySeq t.cs) j) ∘ homAsTerm))=
      L.map (fun t=>evalHom t.d t.cs (((j:K)+1)*((1:K)/3)^j) (((1:K)/3)^j)) := by
      apply List.map_inj_left.mpr
      intro t ht
      exact (evalHom_at_point t (hlen t ht) j).symm
    rw [hh]
    exact hz j
  intro t ht c hc
  exact exponential_poly_independent hchar _ hnd hne hz' (homAsTerm t)
    (List.mem_map.mpr ⟨t,ht,rfl⟩) c hc

structure Curve (K:Type) [Field K] where
  X:K→K
  Y:K→K
  oneX:X 1=1
  oneY:Y 1=1
  leftX:∀j:Nat,X (((1:K)/2)^(j+1))=(X (((1:K)/2)^j)+Y (((1:K)/2)^j))/3
  leftY:∀j:Nat,Y (((1:K)/2)^(j+1))=Y (((1:K)/2)^j)/3
theorem curve_sample (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (C:Curve K) (j:Nat):
    C.X (((1:K)/2)^j)=((j:K)+1)*((1:K)/3)^j ∧
    C.Y (((1:K)/2)^j)=((1:K)/3)^j := by
  have hh:(3:K)≠0 := by
    intro h
    have hn:=hfaith 3 0 (by rw [←Semiring.ofNat_eq_natCast,Semiring.natCast_zero];exact h)
    omega
  induction j with
  | zero=>
    rw [Semiring.pow_zero,Semiring.pow_zero,C.oneX,C.oneY,Semiring.natCast_zero]
    constructor <;> grind
  | succ j ih=>
    rw [C.leftX,C.leftY,ih.1,ih.2,Semiring.pow_succ,Semiring.natCast_succ]
    constructor <;> grind
theorem curve_non_algebraic (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (C:Curve K) (L:List (Hom K))
    (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (h:∀j:Nat,evalPoly L (C.X (((1:K)/2)^j)) (C.Y (((1:K)/2)^j))=0):
    ∀t∈L,∀c∈t.cs,c=0 := by
  apply zero_at_fractal_points hfaith L hd hlen
  intro j
  rw [←(curve_sample hfaith C j).1,←(curve_sample hfaith C j).2]
  exact h j

structure Atom (K:Type) where
  u:Nat
  v:Nat
  c:K
def evAtom (t:Atom K) (x y:K):K := t.c*x^t.u*y^t.v
def evSparse (L:List (Atom K)) (x y:K):K := (L.map (fun t=>evAtom t x y)).sum
def coeff (L:List (Atom K)) (d k:Nat):K :=
  (L.map (fun t=>if t.u+t.v=d ∧ t.u=k then t.c else 0)).sum
def homRow (L:List (Atom K)) (d:Nat):List K :=
  (List.range (d+1)).reverse.map (fun k=>coeff L d k)
def normal (L:List (Atom K)) (N:Nat):List (Hom K) :=
  (List.range N).map (fun d=>⟨d,homRow L d⟩)
theorem normal_nodup (L:List (Atom K)) (N:Nat):((normal L N).map Hom.d).Nodup := by
  unfold normal
  rw [List.map_map]
  simpa [Function.comp_def] using List.nodup_range (n:=N)
theorem normal_length (L:List (Atom K)) (N:Nat) (t:Hom K) (ht:t∈normal L N):t.cs.length=t.d+1 := by
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp ht
  simp [homRow]
theorem sum_append (xs ys:List K):(xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil=>simp;grind
  | cons x xs ih=>simp only [List.cons_append,List.sum_cons,ih];grind
theorem list_sum_add {α:Type} (xs:List α) (f g:α→K):
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil=>simp;grind
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih];grind
theorem list_sum_scale {α:Type} (xs:List α) (a:K) (f:α→K):
    (xs.map (fun x=>a*f x)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil=>simp;grind
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih];grind
theorem list_sum_zero {α:Type} (xs:List α):
    (xs.map (fun _=>(0:K))).sum=0 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih];grind
theorem evalHom_range (d:Nat) (N:Nat) (f:Nat→K) (x y:K):
    evalHom d ((List.range N).reverse.map f) x y=
      ((List.range N).map (fun k=>f k*x^k*y^(d-k))).sum := by
  induction N with
  | zero=>rfl
  | succ N ih=>
    rw [List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.map_cons,evalHom]
    have hl:((List.range N).reverse.map f).length=N := by simp
    rw [hl,ih,List.map_append,sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    grind
theorem single_sum (N k:Nat) (a:K) (hk:k<N):
    ((List.range N).map (fun i=>if i=k then a else 0)).sum=a := by
  induction N with
  | zero=>omega
  | succ N ih=>
    rw [List.range_succ,List.map_append,sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    by_cases he:N=k
    · subst k
      have hh:(List.map (fun i=>if i=N then a else 0) (List.range N))=
          List.map (fun _=>(0:K)) (List.range N) := by
        apply List.map_inj_left.mpr
        intro i hi
        have hlt:=List.mem_range.mp hi
        rw [if_neg (by omega)]
      rw [hh,list_sum_zero,if_pos rfl]
      grind
    · rw [if_neg he,ih (by omega)]
      grind
theorem missing_sum (N k:Nat) (a:K) (hk:N≤k):
    ((List.range N).map (fun i=>if i=k then a else 0)).sum=0 := by
  have hh:(List.map (fun i=>if i=k then a else 0) (List.range N))=
      List.map (fun _=>(0:K)) (List.range N) := by
    apply List.map_inj_left.mpr
    intro i hi
    have hlt:=List.mem_range.mp hi
    rw [if_neg (by omega)]
  rw [hh,list_sum_zero]
theorem eval_normal_atom (t:Atom K) (N:Nat) (h:t.u+t.v<N) (x y:K):
    evalPoly (normal [t] N) x y=evAtom t x y := by
  unfold evalPoly normal
  rw [List.map_map]
  have hsum:(List.map ((fun t=>evalHom t.d t.cs x y) ∘ (fun d=>({d:=d,cs:=homRow [t] d}:Hom K))) (List.range N))=
    (List.range N).map (fun d=>if d=t.u+t.v then evAtom t x y else 0) := by
    apply List.map_inj_left.mpr
    intro d hd
    change evalHom d (homRow [t] d) x y=_
    unfold homRow
    rw [evalHom_range]
    by_cases he:d=t.u+t.v
    · subst d
      have hmap:(List.map (fun k=>coeff [t] (t.u+t.v) k*x^k*y^(t.u+t.v-k)) (List.range (t.u+t.v+1))) =
          List.map (fun k=>if k=t.u then evAtom t x y else 0) (List.range (t.u+t.v+1)) := by
        apply List.map_inj_left.mpr
        intro k hk
        by_cases hku:k=t.u
        · subst k
          simp [coeff,evAtom]
          grind
        · have hh:t.u≠k:=Ne.symm hku
          simp [coeff,hh,hku]
          grind
      rw [hmap,single_sum _ _ _ (by omega),if_pos rfl]
    · have hmap:(List.map (fun k=>coeff [t] d k*x^k*y^(d-k)) (List.range (d+1))) =
          List.map (fun _=>(0:K)) (List.range (d+1)) := by
        apply List.map_inj_left.mpr
        intro k hk
        have hh:t.u+t.v≠d:=Ne.symm he
        simp [coeff,hh]
        grind
      rw [hmap,list_sum_zero,if_neg he]
  rw [hsum,single_sum _ _ _ h]

theorem coeff_cons (t:Atom K) (L:List (Atom K)) (d k:Nat):
    coeff (t::L) d k=coeff [t] d k+coeff L d k := by
  simp only [coeff,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  grind
theorem eval_normal_cons (t:Atom K) (L:List (Atom K)) (N:Nat) (x y:K):
    evalPoly (normal (t::L) N) x y=evalPoly (normal [t] N) x y+evalPoly (normal L N) x y := by
  unfold evalPoly normal
  rw [List.map_map,List.map_map,List.map_map]
  have hmap:(List.map ((fun t=>evalHom t.d t.cs x y) ∘ (fun d=>({d:=d,cs:=homRow (t::L) d}:Hom K))) (List.range N))=
    (List.range N).map (fun d=>evalHom d (homRow [t] d) x y+evalHom d (homRow L d) x y) := by
    apply List.map_inj_left.mpr
    intro d hd
    change evalHom d (homRow (t::L) d) x y=_
    unfold homRow
    rw [evalHom_range,evalHom_range,evalHom_range,←list_sum_add]
    have h:(fun k=>coeff (t::L) d k*x^k*y^(d-k))=
      (fun k=>coeff [t] d k*x^k*y^(d-k)+coeff L d k*x^k*y^(d-k)) := by
      funext k
      rw [coeff_cons]
      grind
    rw [h]
  rw [hmap,list_sum_add]
  rfl
theorem eval_normal_nil (N:Nat) (x y:K):evalPoly (normal [] N) x y=0 := by
  unfold evalPoly normal
  rw [List.map_map]
  have hh:(List.map ((fun t=>evalHom t.d t.cs x y) ∘ (fun d=>({d:=d,cs:=homRow [] d}:Hom K))) (List.range N))=
      List.map (fun _=>(0:K)) (List.range N) := by
    apply List.map_inj_left.mpr
    intro d hd
    change evalHom d (homRow [] d) x y=0
    unfold homRow
    rw [evalHom_range]
    have hm:(List.map (fun k=>coeff [] d k*x^k*y^(d-k)) (List.range (d+1)))=
      List.map (fun _=>(0:K)) (List.range (d+1)) := by
      apply List.map_inj_left.mpr
      intro k hk
      change (0:K)*x^k*y^(d-k)=0
      grind
    rw [hm,list_sum_zero]
  rw [hh,list_sum_zero]
theorem eval_normal (L:List (Atom K)) (N:Nat) (h:∀t∈L,t.u+t.v<N) (x y:K):
    evalPoly (normal L N) x y=evSparse L x y := by
  induction L with
  | nil=>rw [eval_normal_nil];rfl
  | cons t L ih=>
    rw [eval_normal_cons,eval_normal_atom t N (h t (by simp)),ih (fun a ha=>h a (by simp [ha]))]
    rfl
def degreeBound : List (Atom K)→Nat
  | []=>0
  | t::L=>max (t.u+t.v+1) (degreeBound L)
omit [Field K] in
theorem degreeBound_valid (L:List (Atom K)):∀t∈L,t.u+t.v<degreeBound L := by
  induction L with
  | nil=>intro t ht;simp at ht
  | cons t L ih=>
    intro a ha
    rcases List.mem_cons.mp ha with he|he
    · subst a;change t.u+t.v<max (t.u+t.v+1) (degreeBound L);omega
    · have hh:=ih a he
      change a.u+a.v<max (t.u+t.v+1) (degreeBound L)
      omega
theorem coeff_zero_evalHom (d:Nat) (cs:List K) (h:∀c∈cs,c=0) (x y:K):
    evalHom d cs x y=0 := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>
    rw [evalHom,h c (by simp),ih (fun a ha=>h a (by simp [ha]))]
    grind
theorem coeff_zero_evalPoly (L:List (Hom K)) (h:∀t∈L,∀c∈t.cs,c=0) (x y:K):
    evalPoly L x y=0 := by
  unfold evalPoly
  have hm:(L.map (fun t=>evalHom t.d t.cs x y))=L.map (fun _=>(0:K)) := by
    apply List.map_inj_left.mpr
    intro t ht
    exact coeff_zero_evalHom _ _ (h t ht) x y
  rw [hm,list_sum_zero]
theorem sparse_zero_at_fractal (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (L:List (Atom K))
    (hz:∀j:Nat,evSparse L (((j:K)+1)*((1:K)/3)^j) (((1:K)/3)^j)=0):
    ∀x y,evSparse L x y=0 := by
  let N:=degreeBound L
  have hn:∀t∈L,t.u+t.v<N:=degreeBound_valid L
  have hh:∀t∈normal L N,∀c∈t.cs,c=0 := by
    apply zero_at_fractal_points hfaith _ (normal_nodup L N) (fun t ht=>Nat.le_of_eq (normal_length L N t ht))
    intro j
    rw [eval_normal L N hn]
    exact hz j
  intro x y
  rw [←eval_normal L N hn]
  exact coeff_zero_evalPoly _ hh x y

def mulAtom (a b:Atom K):Atom K := ⟨a.u+b.u,a.v+b.v,a.c*b.c⟩
def mulSparse (L M:List (Atom K)):List (Atom K):=L.flatMap (fun a=>M.map (mulAtom a))
theorem evAtom_mul (a b:Atom K) (x y:K):evAtom (mulAtom a b) x y=evAtom a x y*evAtom b x y := by
  unfold evAtom mulAtom
  rw [Semiring.pow_add,Semiring.pow_add]
  grind
theorem evSparse_add (L M:List (Atom K)) (x y:K):evSparse (L++M) x y=evSparse L x y+evSparse M x y := by
  unfold evSparse
  rw [List.map_append,sum_append]
theorem evSparse_mul_single (a:Atom K) (M:List (Atom K)) (x y:K):
    evSparse (M.map (mulAtom a)) x y=evAtom a x y*evSparse M x y := by
  unfold evSparse
  rw [List.map_map,←list_sum_scale]
  congr 1
  apply List.map_inj_left.mpr
  intro b hb
  exact evAtom_mul a b x y
theorem evSparse_mul (L M:List (Atom K)) (x y:K):
    evSparse (mulSparse L M) x y=evSparse L x y*evSparse M x y := by
  induction L with
  | nil=>change 0=0*evSparse M x y;grind
  | cons a L ih=>
    change evSparse (M.map (mulAtom a)++mulSparse L M) x y = (evAtom a x y+evSparse L x y)*evSparse M x y
    rw [evSparse_add,evSparse_mul_single,ih]
    grind
def Const (a:K):List (Atom K):=[⟨0,0,a⟩]
def VarX : List (Atom K):=[⟨1,0,1⟩]
def VarY : List (Atom K):=[⟨0,1,1⟩]
theorem evConst (a x y:K):evSparse (Const a) x y=a := by
  change a*x^0*y^0+0=a
  rw [Semiring.pow_zero,Semiring.pow_zero];grind
theorem evVarX (x y:K):evSparse VarX x y=x := by
  change 1*x^1*y^0+0=x
  rw [Semiring.pow_zero,Semiring.pow_succ,Semiring.pow_zero];grind
theorem evVarY (x y:K):evSparse VarY x y=y := by
  change 1*x^0*y^1+0=y
  rw [Semiring.pow_zero,Semiring.pow_succ,Semiring.pow_zero];grind
def powSparse (L:List (Atom K)):Nat→List (Atom K)
  | 0=>Const 1
  | n+1=>mulSparse (powSparse L n) L
theorem evSparse_pow (L:List (Atom K)) (n:Nat) (x y:K):
    evSparse (powSparse L n) x y=(evSparse L x y)^n := by
  induction n with
  | zero=>rw [powSparse,evConst,Semiring.pow_zero]
  | succ n ih=>rw [powSparse,evSparse_mul,ih,Semiring.pow_succ]
def substituteAtom (A B:List (Atom K)) (t:Atom K):List (Atom K):=
  mulSparse (mulSparse (Const t.c) (powSparse A t.u)) (powSparse B t.v)
def substitute (A B L:List (Atom K)):List (Atom K):=L.flatMap (substituteAtom A B)
theorem eval_substituteAtom (A B:List (Atom K)) (t:Atom K) (x y:K):
    evSparse (substituteAtom A B t) x y=evAtom t (evSparse A x y) (evSparse B x y) := by
  unfold substituteAtom
  rw [evSparse_mul,evSparse_mul,evConst,evSparse_pow,evSparse_pow]
  rfl
theorem eval_substitute (A B L:List (Atom K)) (x y:K):
    evSparse (substitute A B L) x y=evSparse L (evSparse A x y) (evSparse B x y) := by
  induction L with
  | nil=>rfl
  | cons t L ih=>
    change evSparse (substituteAtom A B t++substitute A B L) x y =
      evAtom t (evSparse A x y) (evSparse B x y)+evSparse L (evSparse A x y) (evSparse B x y)
    rw [evSparse_add,eval_substituteAtom,ih]
def leftA : List (Atom K) := mulSparse (Const (1/3)) (VarX++VarY)
def leftB : List (Atom K) := mulSparse (Const (1/3)) VarY
def rightA : List (Atom K) := mulSparse (Const (1/3)) (Const 2++VarX)
def rightB : List (Atom K) := mulSparse (Const (1/3)) (Const 1++VarX++VarY)
theorem eval_leftA (x y:K):evSparse leftA x y=(x+y)/3 := by
  unfold leftA
  rw [evSparse_mul,evConst,evSparse_add,evVarX,evVarY]
  grind
theorem eval_leftB (x y:K):evSparse leftB x y=y/3 := by
  unfold leftB
  rw [evSparse_mul,evConst,evVarY]
  grind
theorem eval_rightA (x y:K):evSparse rightA x y=(2+x)/3 := by
  unfold rightA
  rw [evSparse_mul,evConst,evSparse_add,evConst,evVarX]
  grind
theorem eval_rightB (x y:K):evSparse rightB x y=(1+x+y)/3 := by
  unfold rightB
  rw [evSparse_mul,evConst,evSparse_add,evSparse_add,evConst,evVarX,evVarY]
  grind
theorem left_zero_transfer (h3:(3:K)≠0) (L:List (Atom K))
    (h:∀x y,evSparse (substitute leftA leftB L) x y=0):∀x y,evSparse L x y=0 := by
  intro x y
  have hh:=h (3*x-3*y) (3*y)
  rw [eval_substitute,eval_leftA,eval_leftB] at hh
  have hx:(3*x-3*y+3*y)/3=x:=by grind
  have hy:3*y/3=y:=by grind
  rw [hx,hy] at hh
  exact hh
theorem right_zero_transfer (h3:(3:K)≠0) (L:List (Atom K))
    (h:∀x y,evSparse (substitute rightA rightB L) x y=0):∀x y,evSparse L x y=0 := by
  intro x y
  have hh:=h (3*x-2) (3*y-3*x+1)
  rw [eval_substitute,eval_rightA,eval_rightB] at hh
  have hx:(2+(3*x-2))/3=x:=by grind
  have hy:(1+(3*x-2)+(3*y-3*x+1))/3=y:=by grind
  rw [hx,hy] at hh
  exact hh

def basePoint (j:Nat) : K×K := (((j:K)+1)*((1:K)/3)^j,((1:K)/3)^j)
def mapL (p:K×K):K×K := ((p.1+p.2)/3,p.2/3)
def mapR (p:K×K):K×K := ((2+p.1)/3,(1+p.1+p.2)/3)
def wordPoint : List Bool→Nat→K×K
  | [],j=>basePoint j
  | false::w,j=>mapL (wordPoint w j)
  | true::w,j=>mapR (wordPoint w j)
theorem zero_on_word (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (w:List Bool) (L:List (Atom K))
    (hz:∀j:Nat,evSparse L (wordPoint w j).1 (wordPoint w j).2=0):
    ∀x y,evSparse L x y=0 := by
  have h3:(3:K)≠0 := by
    intro h
    have hn:=hfaith 3 0 (by rw [←Semiring.ofNat_eq_natCast,Semiring.natCast_zero];exact h)
    omega
  induction w generalizing L with
  | nil=>exact sparse_zero_at_fractal hfaith L hz
  | cons b w ih=>
    cases b
    · apply left_zero_transfer h3 L
      apply ih
      intro j
      rw [eval_substitute,eval_leftA,eval_leftB]
      exact hz j
    · apply right_zero_transfer h3 L
      apply ih
      intro j
      rw [eval_substitute,eval_rightA,eval_rightB]
      exact hz j
theorem nonalgebraic_every_cylinder (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (w:List Bool) (L:List (Hom K))
    (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (hz:∀j:Nat,evalPoly L (wordPoint w j).1 (wordPoint w j).2=0):
    ∀t∈L,∀c∈t.cs,c=0 := by
  -- Represent the homogeneous list as an equivalent sparse list, retaining every coefficient.
  let rows : List (Atom K) := L.flatMap (fun t=>
    (List.range t.cs.length).reverse.zip t.cs |>.map (fun p=>⟨p.1,t.d-p.1,p.2⟩))
  have heval:∀x y,evSparse rows x y=evalPoly L x y := by
    intro x y
    have rowEq:∀ d:Nat,∀cs:List K,
      evSparse (((List.range cs.length).reverse.zip cs).map (fun p=>⟨p.1,d-p.1,p.2⟩)) x y=evalHom d cs x y := by
      intro d cs
      induction cs with
      | nil=>rfl
      | cons c cs ih=>
        rw [List.length_cons,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.zip_cons_cons,List.map_cons]
        change c*x^cs.length*y^(d-cs.length)+evSparse (((List.range cs.length).reverse.zip cs).map (fun p=>⟨p.1,d-p.1,p.2⟩)) x y=_
        rw [ih]
        rfl
    unfold rows evalPoly
    clear hz hlen hd rows
    induction L with
    | nil=>rfl
    | cons t L ih=>
      change evSparse ((((List.range t.cs.length).reverse.zip t.cs).map (fun p=>⟨p.1,t.d-p.1,p.2⟩))++
        L.flatMap (fun t=>((List.range t.cs.length).reverse.zip t.cs).map (fun p=>⟨p.1,t.d-p.1,p.2⟩))) x y =
        evalHom t.d t.cs x y+(L.map (fun t=>evalHom t.d t.cs x y)).sum
      rw [evSparse_add,rowEq]
      exact congrArg (fun z=>evalHom t.d t.cs x y+z) ih
  have hzero:∀x y,evSparse rows x y=0 := zero_on_word hfaith w rows (fun j=>by rw [heval];exact hz j)
  apply zero_at_fractal_points hfaith L hd hlen
  intro j
  rw [←heval]
  exact hzero _ _

inductive DyadicParam : K→Prop
  | one : DyadicParam 1
  | left {t:K}:DyadicParam t→DyadicParam (t/2)
  | right {t:K}:DyadicParam t→DyadicParam ((1+t)/2)
def parameter : List Bool→Nat→K
  | [],j=>((1:K)/2)^j
  | false::w,j=>parameter w j/2
  | true::w,j=>(1+parameter w j)/2
theorem param_base (j:Nat):DyadicParam (((1:K)/2)^j) := by
  induction j with
  | zero=>rw [Semiring.pow_zero];exact DyadicParam.one
  | succ j ih=>
    rw [Semiring.pow_succ]
    have hh:((1:K)/2)^j*(1/2)=((1:K)/2)^j/2 := by grind
    rw [hh]
    exact DyadicParam.left ih
theorem param_word (w:List Bool) (j:Nat):DyadicParam (parameter (K:=K) w j) := by
  induction w with
  | nil=>exact param_base j
  | cons b w ih=>
    cases b
    · exact DyadicParam.left ih
    · exact DyadicParam.right ih
structure DyadicCurve (K:Type) [Field K] where
  F:K→K×K
  one:F 1=(1,1)
  left:∀t,DyadicParam t→F (t/2)=mapL (F t)
  right:∀t,DyadicParam t→F ((1+t)/2)=mapR (F t)
theorem dyadic_base_eq (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (C:DyadicCurve K) (j:Nat):
    C.F (parameter [] j)=basePoint j := by
  let C' : Curve K := {
    X:=fun t=>(C.F t).1
    Y:=fun t=>(C.F t).2
    oneX:=congrArg Prod.fst C.one
    oneY:=congrArg Prod.snd C.one
    leftX:=fun j=>by
      rw [Semiring.pow_succ]
      have hh:((1:K)/2)^j*(1/2)=((1:K)/2)^j/2:=by grind
      rw [hh]
      exact congrArg Prod.fst (C.left _ (param_base j))
    leftY:=fun j=>by
      rw [Semiring.pow_succ]
      have hh:((1:K)/2)^j*(1/2)=((1:K)/2)^j/2:=by grind
      rw [hh]
      exact congrArg Prod.snd (C.left _ (param_base j))
  }
  apply Prod.ext
  · simpa [C',parameter,basePoint] using (curve_sample hfaith C' j).1
  · simpa [C',parameter,basePoint] using (curve_sample hfaith C' j).2
theorem dyadic_word_eq (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (C:DyadicCurve K) (w:List Bool) (j:Nat):
    C.F (parameter w j)=wordPoint w j := by
  induction w with
  | nil=>exact dyadic_base_eq hfaith C j
  | cons b w ih=>
    cases b
    · change C.F (parameter w j/2)=mapL (wordPoint w j)
      rw [C.left _ (param_word w j),ih]
    · change C.F ((1+parameter w j)/2)=mapR (wordPoint w j)
      rw [C.right _ (param_word w j),ih]
theorem dyadic_curve_no_polynomial (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m) (C:DyadicCurve K) (w:List Bool) (L:List (Hom K))
    (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (hz:∀j:Nat,evalPoly L (C.F (parameter w j)).1 (C.F (parameter w j)).2=0):
    ∀t∈L,∀c∈t.cs,c=0 := by
  apply nonalgebraic_every_cylinder hfaith w L hd hlen
  intro j
  rw [←dyadic_word_eq hfaith C w]
  exact hz j

section Ordered
variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem base_param_bounds (j:Nat):0≤parameter (K:=K) [] j ∧ parameter (K:=K) [] j≤1 := by
  change 0≤((1:K)/2)^j ∧ ((1:K)/2)^j≤1
  have h2:(0:K)<2 := by grind
  have hh:(0:K)≤1/2 ∧ (1:K)/2≤1 := by grind
  induction j with
  | zero=>rw [Semiring.pow_zero];grind
  | succ j ih=>rw [Semiring.pow_succ];constructor <;> grind
theorem param_bounds (w:List Bool) (j:Nat):0≤parameter (K:=K) w j ∧ parameter (K:=K) w j≤1 := by
  induction w with
  | nil=>exact base_param_bounds j
  | cons b w ih=>
    have h2:(0:K)<2:=by grind
    cases b
    · change 0≤parameter w j/2 ∧ parameter w j/2≤1
      grind
    · change 0≤(1+parameter w j)/2 ∧ (1+parameter w j)/2≤1
      grind
theorem dyadic_approx (n:Nat) (t:K) (h0:0≤t) (h1:t≤1):
    ∃ w:List Bool, w.length=n ∧ ∀j:Nat,t-((1:K)/2)^n≤parameter w j ∧ parameter w j≤t+((1:K)/2)^n := by
  induction n generalizing t with
  | zero=>
    refine ⟨[],rfl,?_⟩
    intro j
    rw [Semiring.pow_zero]
    have := base_param_bounds (K:=K) j
    grind
  | succ n ih=>
    have h2:(0:K)<2:=by grind
    by_cases ht:t≤(1:K)/2
    · have hlt:0≤2*t:=by grind
      have hle:2*t≤1:=by grind
      obtain ⟨w,hw,ha⟩:=ih (2*t) hlt hle
      refine ⟨false::w,by simp [hw],?_⟩
      intro j
      have hh:=ha j
      change t-((1:K)/2)^(n+1)≤parameter w j/2 ∧ parameter w j/2≤t+((1:K)/2)^(n+1)
      rw [Semiring.pow_succ]
      grind
    · have hlt:0≤2*t-1:=by grind
      have hle:2*t-1≤1:=by grind
      obtain ⟨w,hw,ha⟩:=ih (2*t-1) hlt hle
      refine ⟨true::w,by simp [hw],?_⟩
      intro j
      have hh:=ha j
      change t-((1:K)/2)^(n+1)≤(1+parameter w j)/2 ∧ (1+parameter w j)/2≤t+((1:K)/2)^(n+1)
      rw [Semiring.pow_succ]
      grind
theorem no_polynomial_open_interval (hfaith:∀n m:Nat,(n:K)=(m:K)→n=m)
    (hdyadic:∀ε:K,0<ε→∃n:Nat,((1:K)/2)^n<ε)
    (C:DyadicCurve K) (a b:K) (ha:0≤a) (hab:a<b) (hb:b≤1)
    (L:List (Hom K)) (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (hz:∀t:K,a<t→t<b→evalPoly L (C.F t).1 (C.F t).2=0):
    ∀t∈L,∀c∈t.cs,c=0 := by
  have h2:(0:K)<2:=by grind
  have hε:0<(b-a)/2:=by grind
  obtain ⟨n,hn⟩:=hdyadic _ hε
  have h0:0≤(a+b)/2:=by grind
  have h1:(a+b)/2≤1:=by grind
  obtain ⟨w,hw,hj⟩:=dyadic_approx n ((a+b)/2) h0 h1
  apply dyadic_curve_no_polynomial hfaith C w L hd hlen
  intro j
  have hh:=hj j
  apply hz
  · grind
  · grind

theorem nat_nonneg (n:Nat):0≤(n:K) := by
  induction n with
  | zero=>rw [Semiring.natCast_zero];grind
  | succ n ih=>rw [Semiring.natCast_succ];grind
theorem nat_positive (n:Nat) (h:0<n):0<(n:K) := by
  cases n with
  | zero=>omega
  | succ n=>rw [Semiring.natCast_succ];have hh:=nat_nonneg (K:=K) n;grind
theorem nat_faithful (n m:Nat) (h:(n:K)=(m:K)):n=m := by
  by_cases he:n=m
  · exact he
  rcases Nat.lt_or_gt_of_ne he with hl|hl
  · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt hl)
    have hp:=nat_positive (K:=K) k (by omega)
    rw [hk,Semiring.natCast_add] at h
    grind
  · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt hl)
    have hp:=nat_positive (K:=K) k (by omega)
    rw [hk,Semiring.natCast_add] at h
    grind
theorem two_pow_lower (n:Nat):((n+1:Nat):K)≤(2:K)^n := by
  induction n with
  | zero=>rw [Semiring.pow_zero,←Semiring.ofNat_eq_natCast];grind
  | succ n ih=>
    rw [Semiring.pow_succ,Semiring.natCast_succ]
    have hn:=nat_positive (K:=K) (n+1) (by omega)
    have h1:(1:K)≤((n+1:Nat):K) := by rw [Semiring.natCast_succ];have h:=nat_nonneg (K:=K) n;grind
    grind
theorem arch_dyadic (harch:∀x:K,∃n:Nat,x<(n:K)) (ε:K) (he:0<ε):
    ∃n:Nat,((1:K)/2)^n<ε := by
  obtain ⟨n,hn⟩:=harch (1/ε)
  have h2:(0:K)<2:=by grind
  have hh:∀n:Nat,((1:K)/2)^n*(2:K)^n=1 := by
    intro n
    induction n with
    | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];grind
    | succ n ih=>rw [Semiring.pow_succ,Semiring.pow_succ];grind
  have hpow:=two_pow_lower (K:=K) n
  have hpos:(0:K)<(2:K)^n := by have h:=nat_positive (K:=K) (n+1) (by omega);grind
  have hp:=hh n
  have hnn:(n:K)<((n+1:Nat):K) := by rw [Semiring.natCast_succ];grind
  refine ⟨n,?_⟩
  have hb:(1:K)/ε<(2:K)^n:=by grind
  have hm:=OrderedRing.mul_lt_mul_of_pos_left hb he
  have hone:ε*((1:K)/ε)=1:=by grind
  rw [hone] at hm
  by_cases hcon:((1:K)/2)^n<ε
  · exact hcon
  · rcases (show ε<((1:K)/2)^n∨ε=((1:K)/2)^n from by grind) with h|h
    · have ht:=OrderedRing.mul_lt_mul_of_pos_right h hpos
      rw [hp] at ht
      grind
    · rw [h,hp] at hm
      grind
theorem no_polynomial_archimedean (harch:∀x:K,∃n:Nat,x<(n:K)) (C:DyadicCurve K)
    (a b:K) (ha:0≤a) (hab:a<b) (hb:b≤1) (L:List (Hom K))
    (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (hz:∀t:K,a<t→t<b→evalPoly L (C.F t).1 (C.F t).2=0):
    ∀t∈L,∀c∈t.cs,c=0 :=
  no_polynomial_open_interval nat_faithful (arch_dyadic harch) C a b ha hab hb L hd hlen hz

theorem dyadic_param_bounds {t:K} (h:DyadicParam t):0≤t∧t≤1 := by
  induction h with
  | one=>grind
  | left h ih=>
    have h2:(0:K)<2:=by grind
    grind
  | right h ih=>
    have h2:(0:K)<2:=by grind
    grind
def curveFromG (G:K→K) : K→K×K := fun t=>(2*G (1+t)-1,2*G t)
def curveOfG (G:K→K) (h0:∀x:K,x≤0→G x=0) (h2:∀x:K,2≤x→G x=1)
    (h1:G 1=1/2) (hG:∀x:K,3*G x=G (2*x)+G (2*x-1)+G (2*x-2)) : DyadicCurve K := by
  refine ⟨curveFromG G,?_,?_,?_⟩
  · clear hG
    apply Prod.ext
    · change 2*G (1+1)-1=1
      rw [h2 (1+1) (by grind)]
      grind
    · change 2*G 1=1
      rw [h1]
      grind
  · intro t ht
    have hb:=dyadic_param_bounds ht
    apply Prod.ext
    · change 2*G (1+t/2)-1=(2*G (1+t)-1+2*G t)/3
      have h:=hG (1+t/2)
      clear hG
      rw [show 2*(1+t/2)=2+t by grind,show 2+t-1=1+t by grind,show 2+t-2=t by grind,h2 (2+t) (by grind)] at h
      clear h0 h2 h1
      grind
    · change 2*G (t/2)=(2*G t)/3
      have h:=hG (t/2)
      clear hG
      rw [show 2*(t/2)=t by grind,h0 (t-1) (by grind),h0 (t-2) (by grind)] at h
      clear h0 h2 h1
      grind
  · intro t ht
    have hb:=dyadic_param_bounds ht
    apply Prod.ext
    · change 2*G (1+(1+t)/2)-1=(2+(2*G (1+t)-1))/3
      have h:=hG (1+(1+t)/2)
      clear hG
      rw [show 2*(1+(1+t)/2)=3+t by grind,show 3+t-1=2+t by grind,show 3+t-2=1+t by grind,h2 (3+t) (by grind),h2 (2+t) (by grind)] at h
      clear h0 h2 h1
      grind
    · change 2*G ((1+t)/2)=(1+(2*G (1+t)-1)+2*G t)/3
      have h:=hG ((1+t)/2)
      clear hG
      rw [show 2*((1+t)/2)=1+t by grind,show 1+t-1=t by grind,show 1+t-2=t-1 by grind,h0 (t-1) (by grind)] at h
      clear h0 h2 h1
      grind
theorem no_polynomial_distribution (harch:∀x:K,∃n:Nat,x<(n:K)) (G:K→K)
    (h0:∀x:K,x≤0→G x=0) (h2:∀x:K,2≤x→G x=1)
    (h1:G 1=1/2) (hG:∀x:K,3*G x=G (2*x)+G (2*x-1)+G (2*x-2))
    (a b:K) (ha:0≤a) (hab:a<b) (hb:b≤1) (L:List (Hom K))
    (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (hz:∀t:K,a<t→t<b→evalPoly L (2*G (1+t)-1) (2*G t)=0):
    ∀t∈L,∀c∈t.cs,c=0 :=
  no_polynomial_archimedean harch (curveOfG G h0 h2 h1 hG) a b ha hab hb L hd hlen hz

structure IsIntervalCurve (F:K→K×K) : Prop where
  one:F 1=(1,1)
  left:∀t:K,0≤t→t≤1→F (t/2)=mapL (F t)
  right:∀t:K,0≤t→t≤1→F ((1+t)/2)=mapR (F t)
def restrictCurve (F:K→K×K) (h:IsIntervalCurve F):DyadicCurve K :=
  ⟨F,h.one,(fun t ht=>h.left t (dyadic_param_bounds ht).1 (dyadic_param_bounds ht).2),
    (fun t ht=>h.right t (dyadic_param_bounds ht).1 (dyadic_param_bounds ht).2)⟩
theorem no_polynomial_interval_curve (harch:∀x:K,∃n:Nat,x<(n:K))
    (F:K→K×K) (h:IsIntervalCurve F) (a b:K) (ha:0≤a) (hab:a<b) (hb:b≤1) (L:List (Hom K))
    (hd:(L.map Hom.d).Nodup) (hlen:∀t∈L,t.cs.length≤t.d+1)
    (hz:∀t:K,a<t→t<b→evalPoly L (F t).1 (F t).2=0):
    ∀t∈L,∀c∈t.cs,c=0 :=
  no_polynomial_archimedean harch (restrictCurve F h) a b ha hab hb L hd hlen hz
end Ordered



end SmartQ14Algebra











#print axioms SmartQ14Algebra.D_add
#print axioms SmartQ14Algebra.D_scale
#print axioms SmartQ14Algebra.D_zero
#print axioms SmartQ14Algebra.D_comm
#print axioms SmartQ14Algebra.D_iter_comm
#print axioms SmartQ14Algebra.iter_comm
#print axioms SmartQ14Algebra.iter_add
#print axioms SmartQ14Algebra.iter_scale
#print axioms SmartQ14Algebra.iter_zero
#print axioms SmartQ14Algebra.iter_step_right
#print axioms SmartQ14Algebra.iter_eigen
#print axioms SmartQ14Algebra.pow_nonzero
#print axioms SmartQ14Algebra.disjoint_kernel_one
#print axioms SmartQ14Algebra.disjoint_kernel
#print axioms SmartQ14Algebra.total_cons
#print axioms SmartQ14Algebra.total_transform
#print axioms SmartQ14Algebra.valid_transform
#print axioms SmartQ14Algebra.independent_aux
#print axioms SmartQ14Algebra.independent_exponential_polynomial
#print axioms SmartQ14Algebra.D_shift
#print axioms SmartQ14Algebra.D_X
#print axioms SmartQ14Algebra.iter_X
#print axioms SmartQ14Algebra.diff_monomial
#print axioms SmartQ14Algebra.monomial_kills
#print axioms SmartQ14Algebra.monomial_eval
#print axioms SmartQ14Algebra.iter_more_zero
#print axioms SmartQ14Algebra.poly_kills
#print axioms SmartQ14Algebra.factorial_nonzero
#print axioms SmartQ14Algebra.polynomial_zero
#print axioms SmartQ14Algebra.D_exp
#print axioms SmartQ14Algebra.iter_exp
#print axioms SmartQ14Algebra.exp_poly_kills
#print axioms SmartQ14Algebra.exponential_poly_independent
#print axioms SmartQ14Algebra.pow_mul
#print axioms SmartQ14Algebra.pow_pow
#print axioms SmartQ14Algebra.nat_cast_pow
#print axioms SmartQ14Algebra.inv_pow_nonzero
#print axioms SmartQ14Algebra.inv_pow_inj
#print axioms SmartQ14Algebra.evalHom_scale
#print axioms SmartQ14Algebra.evalHom_at_point
#print axioms SmartQ14Algebra.zero_at_fractal_points
#print axioms SmartQ14Algebra.curve_sample
#print axioms SmartQ14Algebra.curve_non_algebraic
#print axioms SmartQ14Algebra.normal_nodup
#print axioms SmartQ14Algebra.normal_length
#print axioms SmartQ14Algebra.sum_append
#print axioms SmartQ14Algebra.list_sum_add
#print axioms SmartQ14Algebra.list_sum_scale
#print axioms SmartQ14Algebra.list_sum_zero
#print axioms SmartQ14Algebra.evalHom_range
#print axioms SmartQ14Algebra.single_sum
#print axioms SmartQ14Algebra.missing_sum
#print axioms SmartQ14Algebra.eval_normal_atom
#print axioms SmartQ14Algebra.coeff_cons
#print axioms SmartQ14Algebra.eval_normal_cons
#print axioms SmartQ14Algebra.eval_normal_nil
#print axioms SmartQ14Algebra.eval_normal
#print axioms SmartQ14Algebra.degreeBound_valid
#print axioms SmartQ14Algebra.coeff_zero_evalHom
#print axioms SmartQ14Algebra.coeff_zero_evalPoly
#print axioms SmartQ14Algebra.sparse_zero_at_fractal
#print axioms SmartQ14Algebra.evAtom_mul
#print axioms SmartQ14Algebra.evSparse_add
#print axioms SmartQ14Algebra.evSparse_mul_single
#print axioms SmartQ14Algebra.evSparse_mul
#print axioms SmartQ14Algebra.evConst
#print axioms SmartQ14Algebra.evVarX
#print axioms SmartQ14Algebra.evVarY
#print axioms SmartQ14Algebra.evSparse_pow
#print axioms SmartQ14Algebra.eval_substituteAtom
#print axioms SmartQ14Algebra.eval_substitute
#print axioms SmartQ14Algebra.eval_leftA
#print axioms SmartQ14Algebra.eval_leftB
#print axioms SmartQ14Algebra.eval_rightA
#print axioms SmartQ14Algebra.eval_rightB
#print axioms SmartQ14Algebra.left_zero_transfer
#print axioms SmartQ14Algebra.right_zero_transfer
#print axioms SmartQ14Algebra.zero_on_word
#print axioms SmartQ14Algebra.nonalgebraic_every_cylinder
#print axioms SmartQ14Algebra.param_base
#print axioms SmartQ14Algebra.param_word
#print axioms SmartQ14Algebra.dyadic_base_eq
#print axioms SmartQ14Algebra.dyadic_word_eq
#print axioms SmartQ14Algebra.dyadic_curve_no_polynomial
#print axioms SmartQ14Algebra.base_param_bounds
#print axioms SmartQ14Algebra.param_bounds
#print axioms SmartQ14Algebra.dyadic_approx
#print axioms SmartQ14Algebra.no_polynomial_open_interval
#print axioms SmartQ14Algebra.nat_nonneg
#print axioms SmartQ14Algebra.nat_positive
#print axioms SmartQ14Algebra.nat_faithful
#print axioms SmartQ14Algebra.two_pow_lower
#print axioms SmartQ14Algebra.arch_dyadic
#print axioms SmartQ14Algebra.no_polynomial_archimedean
#print axioms SmartQ14Algebra.dyadic_param_bounds
#print axioms SmartQ14Algebra.no_polynomial_distribution
#print axioms SmartQ14Algebra.no_polynomial_interval_curve
