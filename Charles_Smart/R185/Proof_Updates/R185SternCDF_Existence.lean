import Std
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace R185SternLimit
open Lean.Grind
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K]
local instance : NatCast K:=Semiring.natCast
def Bounded (f:K→K):Prop :=
 (∀x,0≤f x∧f x≤1)∧(∀x,x≤0→f x=0)∧(∀x,2≤x→f x=1)
def Dist (f g:K→K)(e:K):Prop := ∀x,-e≤f x-g x∧f x-g x≤e
def refineCDF (f:K→K)(x:K):K :=(f (2*x)+f (2*x-1)+f (2*x-2))/3
noncomputable def seed (x:K):K := open Classical in if x≤0 then 0 else if 2≤x then 1 else x/2
def iterateCDF (f:K→K):Nat→K→K
 |0=>f
 |n+1=>refineCDF (iterateCDF f n)
def decay (n:Nat):K:=(2/3:K)^n
theorem seed_bounded : Bounded (seed (K:=K)):=by
 classical
 constructor
 · intro x
   unfold seed
   split <;> rename_i h
   · grind
   · split <;> grind
 · constructor
   · intro x hx;unfold seed;rw[if_pos hx]
   · intro x hx;unfold seed;rw[if_neg (by grind : ¬x≤0),if_pos hx]
theorem refine_bounded (f:K→K)(hf:Bounded f):Bounded (refineCDF f):=by
 constructor
 · intro x
   have h0:=hf.1 (2*x)
   have h1:=hf.1 (2*x-1)
   have h2:=hf.1 (2*x-2)
   unfold refineCDF
   grind
 · constructor
   · intro x hx
     unfold refineCDF
     rw[hf.2.1 _ (by grind),hf.2.1 _ (by grind),hf.2.1 _ (by grind)]
     grind
   · intro x hx
     unfold refineCDF
     rw[hf.2.2 _ (by grind),hf.2.2 _ (by grind),hf.2.2 _ (by grind)]
     grind
theorem iterate_bounded (f:K→K)(hf:Bounded f)(n:Nat):Bounded (iterateCDF f n):=by
 induction n with
 |zero=>exact hf
 |succ n ih=>exact refine_bounded _ ih
theorem contraction (f g:K→K)(hf:Bounded f)(hg:Bounded g)(e:K)(_he:0≤e)(hd:Dist f g e):
 Dist (refineCDF f) (refineCDF g) ((2/3:K)*e):=by
 intro x
 have h0:=hd (2*x)
 have h1:=hd (2*x-1)
 have h2:=hd (2*x-2)
 unfold refineCDF
 by_cases hx:x≤1
 · rw[hf.2.1 _ (by grind : 2*x-2≤0),hg.2.1 _ (by grind : 2*x-2≤0)]
   grind
 · rw[hf.2.2 _ (by grind : 2≤2*x),hg.2.2 _ (by grind : 2≤2*x)]
   grind
theorem decay_zero : decay (K:=K) 0=1:=by unfold decay;rw[Semiring.pow_zero]
theorem decay_succ (n:Nat):decay (K:=K) (n+1)=(2/3:K)*decay n:=by
 unfold decay
 rw[Semiring.pow_succ]
 grind
theorem decay_pos (n:Nat):0<decay (K:=K) n:=by
 induction n with
 |zero=>rw[decay_zero];grind
 |succ n ih=>rw[decay_succ];have hq:(0:K)<2/3:=by grind
             exact OrderedRing.mul_pos hq ih
theorem dist_triangle (f g h:K→K)(a b:K)(hf:Dist f g a)(hg:Dist g h b):Dist f h (a+b):=by
 intro x
 have ha:=hf x
 have hb:=hg x
 grind
theorem iterate_adjacent (f:K→K)(hf:Bounded f)(n:Nat):Dist (iterateCDF f n) (iterateCDF f (n+1)) (decay n):=by
 induction n with
 |zero=>
   rw[decay_zero]
   intro x
   have ha:=hf.1 x
   have hb:=(refine_bounded f hf).1 x
   change -(1:K)≤f x-refineCDF f x∧f x-refineCDF f x≤1
   grind
 |succ n ih=>
   rw[decay_succ]
   exact contraction _ _ (iterate_bounded f hf n) (iterate_bounded f hf (n+1)) _ (by have := decay_pos (K:=K) n;grind) ih
theorem iterate_gap (f:K→K)(hf:Bounded f)(n k:Nat):
 Dist (iterateCDF f n) (iterateCDF f (n+k)) (3*decay n):=by
 induction k generalizing n with
 |zero=>
   intro x
   have hh:=decay_pos (K:=K) n
   grind
 |succ k ih=>
   have h1:=iterate_adjacent f hf n
   have h2:=ih (n+1)
   have h3:=dist_triangle _ _ _ _ _ h1 h2
   rw[decay_succ] at h3
   have he:decay n+3*((2/3:K)*decay n)=3*decay n:=by grind
   rw[he] at h3
   have hn:n+1+k=n+(k+1):=by omega
   rwa[hn] at h3
theorem decay_denominator (n:Nat):1/decay (K:=K) n≥1+(n:K)/2:=by
 induction n with
 |zero=>rw[decay_zero,Semiring.natCast_zero];grind
 |succ n ih=>
   rw[decay_succ,Semiring.natCast_succ]
   have hPos:=decay_pos (K:=K) n
   have h0:(0:K)≤(n:K):=OrderedRing.natCast_nonneg
   have he:1/((2/3:K)*decay n)=(3/2:K)*(1/decay n):=by grind
   rw[he]
   have hq:(0:K)≤3/2:=by grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left ih hq
   grind
theorem decay_small (harch:∀x:K,∃n:Nat,x<(n:K))(e:K)(he:0<e):
 ∃n:Nat,decay n<e:=by
 obtain ⟨n,hn⟩:=harch (2/e)
 refine ⟨n,?_⟩
 have hb:=decay_denominator (K:=K) n
 have hp:=decay_pos (K:=K) n
 by_cases h:decay (K:=K) n<e
 · exact h
 · have hle:e≤decay (K:=K) n:=by grind
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hb (show 0≤decay (K:=K) n by grind)
   have heMul:=OrderedRing.mul_lt_mul_of_pos_right hn he
   have hA:1+(n:K)/2>0:=by grind
   have hM:=OrderedRing.mul_le_mul_of_nonneg_left hle (show 0≤1+(n:K)/2 by grind)
   grind
theorem decay_decreasing (n k:Nat):decay (K:=K) (n+k)≤decay n:=by
 induction k with
 |zero=>simp
 |succ k ih=>
   rw[show n+(k+1)=n+k+1 by omega,decay_succ]
   have hPos:=decay_pos (K:=K) (n+k)
   grind
#print axioms seed_bounded
#print axioms refine_bounded
#print axioms iterate_bounded
#print axioms contraction
#print axioms decay_zero
#print axioms decay_succ
#print axioms decay_pos
#print axioms dist_triangle
#print axioms iterate_adjacent
#print axioms iterate_gap
#print axioms decay_denominator
#print axioms decay_small
#print axioms decay_decreasing
def SeqLimit (f:Nat→K)(x:K):Prop:=∀e:K,0<e→∃N:Nat,∀n:Nat,N≤n→-e≤f n-x∧f n-x≤e
def Cauchy (f:Nat→K):Prop:=∀e:K,0<e→∃N:Nat,∀m n:Nat,N≤m→N≤n→-e≤f m-f n∧f m-f n≤e
def SequentialComplete (K:Type)[Field K][LE K][LT K]:Prop:=
 ∀f:Nat→K,Cauchy f→∃x:K,SeqLimit f x
theorem iterate_cauchy (harch:∀x:K,∃n:Nat,x<(n:K))(f:K→K)(hf:Bounded f)(x:K):
 Cauchy (fun n=>iterateCDF f n x):=by
 intro e he
 obtain ⟨N,hN⟩:=decay_small harch (e/3) (by grind)
 refine ⟨N,?_⟩
 intro m n hm hn
 by_cases hmn:m≤n
 · have h:=iterate_gap f hf m (n-m) x
   rw[show m+(n-m)=n by omega] at h
   have hd:=decay_decreasing (K:=K) N (m-N)
   rw[show N+(m-N)=m by omega] at hd
   grind
 · have h:=iterate_gap f hf n (m-n) x
   rw[show n+(m-n)=m by omega] at h
   have hd:=decay_decreasing (K:=K) N (n-N)
   rw[show N+(n-N)=n by omega] at hd
   grind
theorem limit_unique (f:Nat→K)(a b:K)(ha:SeqLimit f a)(hb:SeqLimit f b):a=b:=by
 by_cases h:a<b
 · let e:K:=(b-a)/3
   have he:0<e:=by unfold e;grind
   obtain ⟨i,hi⟩:=ha e he
   obtain ⟨j,hj⟩:=hb e he
   let n:=max i j
   have h1:=hi n (Nat.le_max_left _ _)
   have h2:=hj n (Nat.le_max_right _ _)
   unfold e at *
   grind
 · by_cases h':b<a
   · let e:K:=(a-b)/3
     have he:0<e:=by unfold e;grind
     obtain ⟨i,hi⟩:=ha e he
     obtain ⟨j,hj⟩:=hb e he
     let n:=max i j
     have h1:=hi n (Nat.le_max_left _ _)
     have h2:=hj n (Nat.le_max_right _ _)
     unfold e at *
     grind
   · grind
theorem limit_upper (f:Nat→K)(a b:K)(ha:SeqLimit f a)(hf:∀n,f n≤b):a≤b:=by
 by_cases h:a≤b
 · exact h
 · obtain ⟨N,hN⟩:=ha ((a-b)/2) (by grind)
   have he:=hN N (Nat.le_refl _)
   have hh:=hf N
   grind
theorem limit_lower (f:Nat→K)(a b:K)(ha:SeqLimit f a)(hf:∀n,b≤f n):b≤a:=by
 by_cases h:b≤a
 · exact h
 · obtain ⟨N,hN⟩:=ha ((b-a)/2) (by grind)
   have he:=hN N (Nat.le_refl _)
   have hh:=hf N
   grind
theorem constant_limit (a:K):SeqLimit (fun _=>a) a:=by
 intro e he
 refine ⟨0,?_⟩
 intro n hn
 grind
theorem shifted_limit (f:Nat→K)(a:K)(ha:SeqLimit f a):SeqLimit (fun n=>f (n+1)) a:=by
 intro e he
 obtain ⟨N,hN⟩:=ha e he
 exact ⟨N,fun n hn=>hN (n+1) (by omega)⟩
theorem bounded_limit (f:Nat→K→K)(G:K→K)(hf:∀n,Bounded (f n))(hLim:∀x,SeqLimit (fun n=>f n x) (G x)):
 Bounded G:=by
 constructor
 · intro x
   exact ⟨limit_lower _ _ 0 (hLim x) (fun n=>(hf n).1 x |>.1),
     limit_upper _ _ 1 (hLim x) (fun n=>(hf n).1 x |>.2)⟩
 · constructor
   · intro x hx
     have he:(fun n=>f n x)=(fun _=>0):=by funext n;exact (hf n).2.1 x hx
     have h:=hLim x
     rw[he] at h
     exact limit_unique _ _ _ h (constant_limit 0)
   · intro x hx
     have he:(fun n=>f n x)=(fun _=>1):=by funext n;exact (hf n).2.2 x hx
     have h:=hLim x
     rw[he] at h
     exact limit_unique _ _ _ h (constant_limit 1)
theorem refine_limit (f:Nat→K→K)(G:K→K)(hLim:∀x,SeqLimit (fun n=>f n x) (G x))(x:K):
 SeqLimit (fun n=>refineCDF (f n) x) (refineCDF G x):=by
 intro e he
 obtain ⟨i,hi⟩:=hLim (2*x) e he
 obtain ⟨j,hj⟩:=hLim (2*x-1) e he
 obtain ⟨k,hk⟩:=hLim (2*x-2) e he
 refine ⟨max i (max j k),?_⟩
 intro n hn
 have h1:=hi n (Nat.le_trans (Nat.le_max_left _ _) hn)
 have h2:=hj n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
 have h3:=hk n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
 unfold refineCDF
 grind
theorem actual_limit_exists (harch:∀x:K,∃n:Nat,x<(n:K))(hc:SequentialComplete K)
 (f:K→K)(hf:Bounded f):
 ∃G:K→K,Bounded G∧(∀x,SeqLimit (fun n=>iterateCDF f n x) (G x))∧(∀x,refineCDF G x=G x):=by
 classical
 have he:∀x:K,∃a:K,SeqLimit (fun n=>iterateCDF f n x) a:=fun x=>hc _ (iterate_cauchy harch f hf x)
 let G:=fun x=>Classical.choose (he x)
 have hLim:∀x,SeqLimit (fun n=>iterateCDF f n x) (G x):=fun x=>Classical.choose_spec (he x)
 refine ⟨G,bounded_limit _ _ (iterate_bounded f hf) hLim,hLim,?_⟩
 intro x
 have h1:=refine_limit _ G hLim x
 have h2:=shifted_limit _ _ (hLim x)
 exact limit_unique _ _ _ h1 h2
#print axioms iterate_cauchy
#print axioms limit_unique
#print axioms limit_upper
#print axioms limit_lower
#print axioms constant_limit
#print axioms shifted_limit
#print axioms bounded_limit
#print axioms refine_limit
#print axioms actual_limit_exists
theorem fixed_unique (harch:∀x:K,∃n:Nat,x<(n:K))(f g:K→K)(hf:Bounded f)(hg:Bounded g)
 (hF:∀x,refineCDF f x=f x)(hG:∀x,refineCDF g x=g x):f=g:=by
 have hd:∀n,Dist f g (decay n):=by
   intro n
   induction n with
   |zero=>
     rw[decay_zero]
     intro x
     have h1:=hf.1 x
     have h2:=hg.1 x
     grind
   |succ n ih=>
     rw[decay_succ]
     have h:=contraction f g hf hg _ (by have :=decay_pos (K:=K) n;grind) ih
     intro x
     have hx:=h x
     rw[hF,hG] at hx
     exact hx
 funext x
 by_cases h:f x<g x
 · obtain ⟨n,hn⟩:=decay_small harch (g x-f x) (by grind)
   have hx:=hd n x
   grind
 · by_cases h':g x<f x
   · obtain ⟨n,hn⟩:=decay_small harch (f x-g x) (by grind)
     have hx:=hd n x
     grind
   · grind
def reflectCDF (f:K→K)(x:K):K:=1-f (2-x)
theorem reflect_bounded (f:K→K)(hf:Bounded f):Bounded (reflectCDF f):=by
 constructor
 · intro x;have h:=hf.1 (2-x);unfold reflectCDF;grind
 · constructor
   · intro x hx;unfold reflectCDF;rw[hf.2.2 _ (by grind)];grind
   · intro x hx;unfold reflectCDF;rw[hf.2.1 _ (by grind)];grind
theorem reflect_refine (f:K→K)(x:K):refineCDF (reflectCDF f) x=reflectCDF (refineCDF f) x:=by
 unfold refineCDF reflectCDF
 rw[show 2-(2*x-1)=2*(2-x)-1 by grind,show 2-(2*x-2)=2*(2-x) by grind,
   show 2-2*x=2*(2-x)-2 by grind]
 grind
theorem fixed_symmetric (harch:∀x:K,∃n:Nat,x<(n:K))(f:K→K)(hf:Bounded f)(hF:∀x,refineCDF f x=f x):
 ∀x,f (2-x)=1-f x:=by
 have hR:∀x,refineCDF (reflectCDF f) x=reflectCDF f x:=by
   intro x;rw[reflect_refine];unfold reflectCDF;rw[hF]
 have hh:=fixed_unique harch f (reflectCDF f) hf (reflect_bounded f hf) hF hR
 intro x
 have h:=congrFun hh x
 unfold reflectCDF at h
 grind
theorem fixed_midpoint (harch:∀x:K,∃n:Nat,x<(n:K))(f:K→K)(hf:Bounded f)(hF:∀x,refineCDF f x=f x):f 1=1/2:=by
 have h:=fixed_symmetric harch f hf hF 1
 rw[show (2:K)-1=1 by grind] at h
 grind
def Mono (f:K→K):Prop:=∀x y,x≤y→f x≤f y
theorem seed_mono : Mono (seed (K:=K)):=by
 classical
 intro x y h
 by_cases hx:x≤0
 · have h0:=seed_bounded (K:=K)
   rw[h0.2.1 x hx]
   exact (h0.1 y).1
 · by_cases hy:2≤y
   · have h0:=seed_bounded (K:=K)
     rw[h0.2.2 y hy]
     exact (h0.1 x).2
   · unfold seed
     rw[if_neg hx,if_neg (by grind : ¬2≤x),if_neg (by grind : ¬y≤0),if_neg hy]
     grind
theorem refine_mono (f:K→K)(hf:Mono f):Mono (refineCDF f):=by
 intro x y hxy
 have h0:=hf (2*x) (2*y) (by grind)
 have h1:=hf (2*x-1) (2*y-1) (by grind)
 have h2:=hf (2*x-2) (2*y-2) (by grind)
 unfold refineCDF
 grind
theorem iterate_mono (f:K→K)(hf:Mono f)(n:Nat):Mono (iterateCDF f n):=by
 induction n with
 |zero=>exact hf
 |succ n ih=>exact refine_mono _ ih
theorem limit_mono (f:Nat→K→K)(G:K→K)(hf:∀n,Mono (f n))(hLim:∀x,SeqLimit (fun n=>f n x) (G x)):
 Mono G:=by
 intro x y hxy
 by_cases h:G x≤G y
 · exact h
 · let e:K:=(G x-G y)/3
   have he:0<e:=by unfold e;grind
   obtain ⟨i,hi⟩:=hLim x e he
   obtain ⟨j,hj⟩:=hLim y e he
   let n:=max i j
   have h1:=hi n (Nat.le_max_left _ _)
   have h2:=hj n (Nat.le_max_right _ _)
   have h3:=hf n x y hxy
   unfold e at *
   grind
theorem iterate_uniform_limit (f:K→K)(hf:Bounded f)(G:K→K)
 (hLim:∀x,SeqLimit (fun n=>iterateCDF f n x) (G x))(n:Nat):
 Dist (iterateCDF f n) G (3*decay n):=by
 intro x
 have hShift:SeqLimit (fun k=>iterateCDF f n x-iterateCDF f (n+k) x) (iterateCDF f n x-G x):=by
   intro e he
   obtain ⟨N,hN⟩:=hLim x e he
   refine ⟨N,?_⟩
   intro k hk
   have hh:=hN (n+k) (by omega)
   grind
 exact ⟨limit_lower _ _ _ hShift (fun k=>(iterate_gap f hf n k x).1),
        limit_upper _ _ _ hShift (fun k=>(iterate_gap f hf n k x).2)⟩
#print axioms fixed_unique
#print axioms reflect_bounded
#print axioms reflect_refine
#print axioms fixed_symmetric
#print axioms fixed_midpoint
#print axioms seed_mono
#print axioms refine_mono
#print axioms iterate_mono
#print axioms limit_mono
#print axioms iterate_uniform_limit
def Lip (f:K→K)(L:K):Prop:=∀x y,x≤y→0≤f y-f x∧f y-f x≤L*(y-x)
theorem seed_lip : Lip (seed (K:=K)) (1/2):=by
 classical
 intro x y hxy
 have h0:=seed_bounded (K:=K)
 have hm:=seed_mono (K:=K) x y hxy
 constructor
 · grind
 · by_cases hx:x≤0
   · rw[h0.2.1 x hx]
     by_cases hy:y≤0
     · rw[h0.2.1 y hy];grind
     · by_cases hy2:2≤y
       · rw[h0.2.2 y hy2];grind
       · unfold seed
         rw[if_neg hy,if_neg hy2]
         grind
   · by_cases hx2:2≤x
     · rw[h0.2.2 x hx2,h0.2.2 y (by grind)]
       grind
     · by_cases hy2:2≤y
       · rw[h0.2.2 y hy2]
         unfold seed
         rw[if_neg hx,if_neg hx2]
         grind
       · unfold seed
         rw[if_neg (by grind : ¬y≤0),if_neg hy2,if_neg hx,if_neg hx2]
         grind
theorem refine_lip (f:K→K)(L:K)(hf:Lip f L):Lip (refineCDF f) (2*L):=by
 intro x y hxy
 have h0:=hf (2*x) (2*y) (by grind)
 have h1:=hf (2*x-1) (2*y-1) (by grind)
 have h2:=hf (2*x-2) (2*y-2) (by grind)
 unfold refineCDF
 grind
theorem iterate_seed_lip (n:Nat):Lip (iterateCDF (seed (K:=K)) n) ((2:K)^n/2):=by
 induction n with
 |zero=>rw[Semiring.pow_zero];exact seed_lip
 |succ n ih=>
   rw[Semiring.pow_succ]
   have he:(2:K)^n*2/2=2*((2:K)^n/2):=by grind
   rw[he]
   exact refine_lip _ _ ih
def UniformContinuous (f:K→K):Prop:=
 ∀e:K,0<e→∃δ:K,0<δ∧∀x y:K,-δ≤x-y→x-y≤δ→-e≤f x-f y∧f x-f y≤e
theorem actual_limit_continuous (harch:∀x:K,∃n:Nat,x<(n:K))(G:K→K)
 (hLim:∀x,SeqLimit (fun n=>iterateCDF (seed (K:=K)) n x) (G x)):UniformContinuous G:=by
 intro e he
 obtain ⟨n,hn⟩:=decay_small harch (e/12) (by grind)
 let L:K:=(2:K)^n/2
 have hPow:∀m:Nat,0<(2:K)^m:=by
   intro m
   induction m with
   |zero=>rw[Semiring.pow_zero];grind
   |succ k ih=>
     rw[Semiring.pow_succ]
     exact OrderedRing.mul_pos ih (by grind)
 have hL:0<L:=by unfold L;have hh:=hPow n;grind
 let δ:K:=e/(2*L)
 have hd:0<δ:=by
   unfold δ
   have hDen:0<2*L:=OrderedRing.mul_pos (by grind : (0:K)<2) hL
   have hinv:0<(2*L)⁻¹:=by
     by_cases h:0<(2*L)⁻¹
     · exact h
     · have hm:=OrderedRing.mul_le_mul_of_nonneg_left (show (2*L)⁻¹≤0 by grind) (show 0≤2*L by grind)
       grind
   rw[Field.div_eq_mul_inv]
   exact OrderedRing.mul_pos he hinv
 refine ⟨δ,hd,?_⟩
 intro x y hxy1 hxy2
 have hf:=iterate_seed_lip (K:=K) n
 let f:=iterateCDF (seed (K:=K)) n
 have hU:=iterate_uniform_limit _ seed_bounded G hLim n
 have hx:=hU x
 have hy:=hU y
 have hLip:-(e/2)≤f x-f y∧f x-f y≤e/2:=by
   have hEq:L*δ=e/2:=by unfold δ;grind
   by_cases h:x≤y
   · have hh:=hf x y h
     have hD:y-x≤δ:=by grind
     have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hD (show 0≤L by grind)
     change 0≤f y-f x∧f y-f x≤L*(y-x) at hh
     rw[hEq] at hMul
     grind
   · have hh:=hf y x (by grind)
     have hMul:=OrderedRing.mul_le_mul_of_nonneg_left hxy2 (show 0≤L by grind)
     change 0≤f x-f y∧f x-f y≤L*(x-y) at hh
     rw[hEq] at hMul
     grind
 change -(3*decay n)≤f x-G x∧f x-G x≤3*decay n at hx
 change -(3*decay n)≤f y-G y∧f y-G y≤3*decay n at hy
 grind
#print axioms seed_lip
#print axioms refine_lip
#print axioms iterate_seed_lip
#print axioms actual_limit_continuous
theorem stern_cdf_exists (harch:∀x:K,∃n:Nat,x<(n:K))(hc:SequentialComplete K):
 ∃G:K→K,Bounded G∧Mono G∧UniformContinuous G∧G 1=1/2∧
 (∀x,3*G x=G (2*x)+G (2*x-1)+G (2*x-2))∧
 (∀x,SeqLimit (fun n=>iterateCDF (seed (K:=K)) n x) (G x)):=by
 obtain ⟨G,hB,hLim,hFix⟩:=actual_limit_exists harch hc seed seed_bounded
 refine ⟨G,hB,limit_mono _ _ (iterate_mono _ seed_mono) hLim,actual_limit_continuous harch G hLim,
   fixed_midpoint harch G hB hFix,?_,hLim⟩
 intro x
 have h:=hFix x
 unfold refineCDF at h
 grind
def sternFrac (G:K→K)(t:K):K:=G t+G (1+t)-1/2
theorem stern_two_values (G:K→K)(hB:Bounded G)(_h1:G 1=1/2)
 (hG:∀x,3*G x=G (2*x)+G (2*x-1)+G (2*x-2))(t:K)(ht:0≤t)(hT:t≤1):
 (4*sternFrac G t-6*sternFrac G (t/2),6*sternFrac G (t/2)-2*sternFrac G t)=(2*G (1+t)-1,2*G t):=by
 have ha:=hG (t/2)
 have hb:=hG (1+t/2)
 rw[show 2*(t/2)=t by grind,hB.2.1 _ (by grind : t-1≤0),hB.2.1 _ (by grind : t-2≤0)] at ha
 rw[show 2*(1+t/2)=2+t by grind,show 2+t-1=1+t by grind,show 2+t-2=t by grind,hB.2.2 _ (by grind : 2≤2+t)] at hb
 unfold sternFrac
 apply Prod.ext <;> grind
#print axioms stern_cdf_exists
#print axioms stern_two_values
noncomputable def pointCDF (a x:K):K:=open Classical in if a≤x then 1 else 0
noncomputable def digitValues : Nat→List K
 |0=>[1]
 |n+1=>((digitValues n).map (fun x=>x/2)) ++ ((digitValues n).map (fun x=>(1+x)/2)) ++ ((digitValues n).map (fun x=>(2+x)/2))
noncomputable def cdfList (L:List K)(x:K):K:=((L.map (fun a=>pointCDF a x)).sum)/(L.length:K)
theorem digit_length (n:Nat):(digitValues (K:=K) n).length=3^n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   simp only[digitValues,List.length_append,List.length_map,ih,Nat.pow_succ]
   omega
theorem point_seed_bounded : Bounded (pointCDF (K:=K) 1):=by
 classical
 constructor
 · intro x
   unfold pointCDF
   split <;> grind
 · constructor
   · intro x hx;unfold pointCDF;rw[if_neg (by grind : ¬1≤x)]
   · intro x hx;unfold pointCDF;rw[if_pos (by grind : 1≤x)]
theorem point_affine (a x e:K):pointCDF ((e+a)/2) x=pointCDF a (2*x-e):=by
 classical
 unfold pointCDF
 by_cases h:(e+a)/2≤x
 · rw[if_pos h,if_pos (by grind)]
 · rw[if_neg h,if_neg (by grind)]
theorem finite_sum_append (A B:List K):(A++B).sum=A.sum+B.sum:=by
 induction A with
 |nil=>simp only[List.nil_append,List.sum_nil];grind
 |cons a A ih=>simp only[List.cons_append,List.sum_cons,ih];grind
theorem digit_cdf_step (n:Nat)(x:K):cdfList (digitValues (K:=K) (n+1)) x=
 refineCDF (cdfList (digitValues n)) x:=by
 unfold cdfList refineCDF
 rw[digit_length,digit_length]
 have hLen:(0:K)<((3^n:Nat):K):=by
   have hh:0<3^n:=Nat.pow_pos (by decide)
   cases h:3^n with
   |zero=>omega
   |succ k=>
     rw[Semiring.natCast_succ]
     have h0:(0:K)≤(k:K):=OrderedRing.natCast_nonneg
     grind
 have h0:((digitValues (K:=K) (n+1)).map (fun a=>pointCDF a x)).sum=
    ((digitValues n).map (fun a=>pointCDF a (2*x))).sum+
    ((digitValues n).map (fun a=>pointCDF a (2*x-1))).sum+
    ((digitValues n).map (fun a=>pointCDF a (2*x-2))).sum:=by
      simp only[digitValues,List.map_append,finite_sum_append,List.map_map,Function.comp_def]
      have hEq:(fun a:K=>pointCDF (a/2) x)=(fun a=>pointCDF a (2*x)):=by
        funext a
        have h:=point_affine a x 0
        rw[show (0:K)+a=a by grind,show 2*x-0=2*x by grind] at h
        exact h
      rw[hEq]
      have hEq1:(fun a:K=>pointCDF ((1+a)/2) x)=(fun a=>pointCDF a (2*x-1)):=by
        funext a
        exact point_affine a x 1
      have hEq2:(fun a:K=>pointCDF ((2+a)/2) x)=(fun a=>pointCDF a (2*x-2)):=by
        funext a
        exact point_affine a x 2
      rw[hEq1,hEq2]
 rw[h0,Nat.pow_succ,Semiring.natCast_mul]
 have hf:((3:Nat):K)=3:=by grind
 rw[hf]
 grind
theorem digit_cdf_iterate (n:Nat):cdfList (digitValues (K:=K) n)=iterateCDF (pointCDF 1) n:=by
 induction n with
 |zero=>
   funext x
   unfold cdfList digitValues iterateCDF
   simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
   grind
 |succ n ih=>
   funext x
   rw[digit_cdf_step,ih]
   rfl
theorem digit_cdf_same_limit (harch:∀x:K,∃n:Nat,x<(n:K))(hc:SequentialComplete K)
 (G:K→K)(hB:Bounded G)(hEq:∀x,3*G x=G (2*x)+G (2*x-1)+G (2*x-2)):
 ∀x,SeqLimit (fun n=>cdfList (digitValues (K:=K) n) x) (G x):=by
 obtain ⟨H,hHB,hLim,hFix⟩:=actual_limit_exists harch hc (pointCDF 1) point_seed_bounded
 have hG:∀x,refineCDF G x=G x:=by
    intro x
    unfold refineCDF
    have h:=hEq x
    grind
 have hSame:=fixed_unique harch H G hHB hB hFix hG
 rw[hSame] at hLim
 intro x
 have he:(fun n=>cdfList (digitValues (K:=K) n) x)=(fun n=>iterateCDF (pointCDF 1) n x):=by
   funext n
   rw[digit_cdf_iterate]
 rw[he]
 exact hLim x
#print axioms digit_length
#print axioms point_seed_bounded
#print axioms point_affine
#print axioms digit_cdf_step
#print axioms digit_cdf_iterate
#print axioms digit_cdf_same_limit
end R185SternLimit
