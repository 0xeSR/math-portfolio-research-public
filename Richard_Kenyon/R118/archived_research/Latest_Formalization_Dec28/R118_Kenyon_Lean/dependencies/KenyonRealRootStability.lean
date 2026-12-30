import SmartPlanarLegendre
namespace KenyonRealRootStability
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeTrace SmartMatrixLimit SmartCompactSequence SmartRealCompactness SmartWedgeMinimum SmartPlanarLegendre
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance:NatCast K:=Semiring.natCast

def evalP : (n:Nat)→V (K:=K) (n+1)→K→K
 |0,c,_=>c 0
 |n+1,c,x=>c 0+x*evalP n (fun i=>c i.succ) x

def diffP : (n:Nat)→V (K:=K) (n+1)→K→K→K
 |0,_,_,_=>0
 |n+1,c,x,y=>evalP n (fun i=>c i.succ) x+y*diffP n (fun i=>c i.succ) x y

def revP : (n:Nat)→V (K:=K) (n+1)→K→K
 |0,c,_=>c 0
 |n+1,c,z=>revP n (fun i=>c i.succ) z+c 0*z^(n+1)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem divided_difference (n:Nat)(c:V (K:=K) (n+1))(x y:K):
 evalP n c x-evalP n c y=(x-y)*diffP n c x y:=by
 induction n with
 |zero=>simp[evalP,diffP];grind
 |succ n ih=>
   change c 0+x*evalP n (fun i=>c i.succ) x-(c 0+y*evalP n (fun i=>c i.succ) y) =
     (x-y)*(evalP n (fun i=>c i.succ) x+y*diffP n (fun i=>c i.succ) x y)
   have h:=ih (fun i=>c i.succ)
   grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reverse_identity (n:Nat)(c:V (K:=K) (n+1))(x:K)(hx:x≠0):
 evalP n c x*(x⁻¹)^n=revP n c x⁻¹:=by
 induction n with
 |zero=>simp[evalP,revP];grind
 |succ n ih=>
   change (c 0+x*evalP n (fun i=>c i.succ) x)*(x⁻¹)^(n+1)=
      revP n (fun i=>c i.succ) x⁻¹+c 0*(x⁻¹)^(n+1)
   have h:=ih (fun i=>c i.succ)
   have hcan:x*x⁻¹=1:=Field.mul_inv_cancel hx
   rw[←h,Semiring.pow_succ]
   grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reverse_at_zero (n:Nat)(c:V (K:=K) (n+1)):
 revP n c 0=c (Fin.last n):=by
 induction n with
 |zero=>rfl
 |succ n ih=>
   change revP n (fun i=>c i.succ) 0+c 0*(0:K)^(n+1)=c (Fin.last (n+1))
   rw[ih,Semiring.pow_succ]
   have h:(Fin.last n).succ=Fin.last (n+1):=by apply Fin.ext;rfl
   rw[h];grind

theorem conv_pow (f:Nat→K)(a:K)(h:Conv f a)(n:Nat):Conv (fun k=>f k^n) (a^n):=by
 induction n with
 |zero=>
   have he:(fun k=>f k^0)=(fun _=>1):=by funext k;rw[Semiring.pow_zero]
   rw[he,Semiring.pow_zero];exact conv_const 1
 |succ n ih=>
   have he:(fun k=>f k^(n+1))=(fun k=>f k^n*f k):=by funext k;rw[Semiring.pow_succ]
   rw[he,Semiring.pow_succ]
   exact conv_mul _ _ _ _ ih h

theorem conv_evalP (n:Nat)(cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))(xs:Nat→K)(x:K)
 (hc:∀i,Conv (fun k=>cs k i) (c i))(hx:Conv xs x):
 Conv (fun k=>evalP n (cs k) (xs k)) (evalP n c x):=by
 induction n with
 |zero=>exact hc 0
 |succ n ih=>
   change Conv (fun k=>cs k 0+xs k*evalP n (fun i=>(cs k) i.succ) (xs k)) (c 0+x*evalP n (fun i=>c i.succ) x)
   exact conv_add _ _ _ _ (hc 0) (conv_mul _ _ _ _ hx (ih _ _ (fun i=>hc i.succ)))

theorem conv_diffP (n:Nat)(cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))(xs ys:Nat→K)(x y:K)
 (hc:∀i,Conv (fun k=>cs k i) (c i))(hx:Conv xs x)(hy:Conv ys y):
 Conv (fun k=>diffP n (cs k) (xs k) (ys k)) (diffP n c x y):=by
 induction n with
 |zero=>exact conv_const 0
 |succ n ih=>
   change Conv (fun k=>evalP n (fun i=>(cs k) i.succ) (xs k)+ys k*diffP n (fun i=>(cs k) i.succ) (xs k) (ys k))
      (evalP n (fun i=>c i.succ) x+y*diffP n (fun i=>c i.succ) x y)
   exact conv_add _ _ _ _ (conv_evalP n _ _ _ _ (fun i=>hc i.succ) hx)
      (conv_mul _ _ _ _ hy (ih _ _ (fun i=>hc i.succ)))

theorem conv_revP (n:Nat)(cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))(xs:Nat→K)(x:K)
 (hc:∀i,Conv (fun k=>cs k i) (c i))(hx:Conv xs x):
 Conv (fun k=>revP n (cs k) (xs k)) (revP n c x):=by
 induction n with
 |zero=>exact hc 0
 |succ n ih=>
   change Conv (fun k=>revP n (fun i=>(cs k) i.succ) (xs k)+cs k 0*(xs k)^(n+1))
      (revP n (fun i=>c i.succ) x+c 0*x^(n+1))
   exact conv_add _ _ _ _ (ih _ _ (fun i=>hc i.succ)) (conv_mul _ _ _ _ (hc 0) (conv_pow xs x hx (n+1)))

theorem conv_unique (f:Nat→K)(a b:K)(ha:Conv f a)(hb:Conv f b):a=b:=by
 have h1:=conv_le f f a b ha hb (fun _=>Std.le_refl _)
 have h2:=conv_le f f b a hb ha (fun _=>Std.le_refl _)
 grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem conv_reindex_ge (f:Nat→K)(a:K)(hf:Conv f a)(φ:Nat→Nat)(hφ:∀k,k≤φ k):
 Conv (fun k=>f (φ k)) a:=by
 intro eps he
 obtain ⟨N,hN⟩:=hf eps he
 exact ⟨N,fun k hk=>hN (φ k) (Nat.le_trans hk (hφ k))⟩

theorem conv_by_bound (f e:Nat→K)(a:K)(hE:Conv e 0)(hBound:∀k,Bound (e k) (f k-a)):Conv f a:=by
 intro eps he
 obtain ⟨N,hN⟩:=hE eps he
 refine ⟨N,?_⟩
 intro k hk
 have h1:=hN k hk
 have h2:=hBound k
 unfold Bound at *
 grind

def ScalarCont (f:K→K):Prop:=∀xs:Nat→K,∀x:K,Conv xs x→Conv (fun k=>f (xs k)) (f x)

theorem continuous_local_from_seq (sup:SupExists (K:=K))(f:K→K)(hF:ScalarCont f)(x eps:K)(he:0<eps):
 ∃δ:K,0<δ∧∀y,Bound δ (y-x)→Bound eps (f y-f x):=by
 by_cases h:∃δ:K,0<δ∧∀y,Bound δ (y-x)→Bound eps (f y-f x)
 · exact h
 · exfalso
   obtain ⟨ds,hPos,hD⟩:=positive_null_from_sup sup
   have hBad:∀k,∃y,Bound (ds k) (y-x)∧¬Bound eps (f y-f x):=by
     intro k
     by_cases h2:∃y,Bound (ds k) (y-x)∧¬Bound eps (f y-f x)
     · exact h2
     · exfalso;apply h;refine ⟨ds k,hPos k,?_⟩
       intro y hy
       by_cases h3:Bound eps (f y-f x)
       · exact h3
       · exfalso;exact h2 ⟨y,hy,h3⟩
   let ys:Nat→K:=fun k=>Classical.choose (hBad k)
   have hys:=conv_by_bound ys ds x hD (fun k=>(Classical.choose_spec (hBad k)).1)
   obtain ⟨N,hN⟩:=hF ys x hys eps he
   exact (Classical.choose_spec (hBad N)).2 (hN N (Nat.le_refl _))

theorem ivt (sup:SupExists (K:=K))(f:K→K)(hF:ScalarCont f)(a b:K)(hab:a<b)
 (ha:f a<0)(hb:0<f b):
 ∃r,a<r∧r<b∧f r=0:=by
 let S:K→Prop:=fun x=>a≤x∧x≤b∧f x≤0
 have hne:∃x,S x:=⟨a,by unfold S;grind⟩
 have hB:∃M,∀x,S x→x≤M:=⟨b,fun x hx=>hx.2.1⟩
 obtain ⟨r,hUp,hNear⟩:=sup S hne hB
 have har:a≤r:=hUp a (by unfold S;grind)
 have hrb:r≤b:=by
   by_cases hh:r≤b
   · exact hh
   · exfalso
     obtain ⟨x,hx,hxNear⟩:=hNear ((r-b)*(2:K)⁻¹) (OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (by grind)))
     have hb':=hx.2.1
     have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     grind
 have hRoot:f r=0:=by
   by_cases hPos:0<f r
   · exfalso
     let eps:=f r*(2:K)⁻¹
     have he:0<eps:=OrderedRing.mul_pos hPos (Field.IsOrdered.inv_pos_iff.mpr (by grind))
     obtain ⟨δ,hδ,hCont⟩:=continuous_local_from_seq sup f hF r eps he
     obtain ⟨x,hx,hxNear⟩:=hNear δ hδ
     have hxr:=hUp x hx
     have hP:=hCont x (by unfold Bound;grind)
     have hf:=hx.2.2
     have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have h2:2*eps=f r:=by unfold eps;grind
     unfold Bound at hP
     grind
   · by_cases hNeg:f r<0
     · exfalso
       have hlt:r<b:=by
         by_cases he:r=b
         · rw[he] at hNeg;grind
         · grind
       let eps:=(-f r)*(2:K)⁻¹
       have he:0<eps:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
       obtain ⟨δ,hδ,hCont⟩:=continuous_local_from_seq sup f hF r eps he
       obtain ⟨d,hd,hdδ,hdb⟩:=SmartLiftedTouch.positive_small δ (b-r) hδ (by grind)
       have hP:=hCont (r+d) (by unfold Bound;grind)
       have hc:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
       have h2:2*eps= -f r:=by unfold eps;grind
       have hS:S (r+d):=by unfold S;unfold Bound at hP;grind
       have h:=hUp _ hS
       grind
     · grind
 have h1:a<r:=by
   by_cases he:a=r
   · rw[←he] at hRoot;grind
   · grind
 have h2:r<b:=by
   by_cases he:r=b
   · rw[he] at hRoot;grind
   · grind
 exact ⟨r,h1,h2,hRoot⟩

theorem reciprocal_upper (x eps:K)(he:0<eps)(hx:eps⁻¹<x):0<x⁻¹∧x⁻¹≤eps:=by
 have hei:0<eps⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 have hxp:0<x:=Std.lt_trans hei hx
 have hxi:0<x⁻¹:=Field.IsOrdered.inv_pos_iff.mpr hxp
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt hx) (Std.le_of_lt hxi)
 have hc:x*x⁻¹=1:=Field.mul_inv_cancel (by grind)
 rw[hc] at h1
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (Std.le_of_lt he)
 have hcan:eps*eps⁻¹=1:=Field.mul_inv_cancel (by grind)
 refine ⟨hxi,?_⟩
 have heq:eps*(eps⁻¹*x⁻¹)=x⁻¹:=by calc
   _=(eps*eps⁻¹)*x⁻¹:=by grind
   _=_:=by rw[hcan];grind
 rw[heq] at h2
 grind

theorem inverse_outside_bound (x B eps:K)(he:0<eps)(hB:eps⁻¹≤B)(hOut:¬Bound B x):Bound eps x⁻¹:=by
 have hpos:0<eps⁻¹:=Field.IsOrdered.inv_pos_iff.mpr he
 by_cases hx:eps⁻¹<x
 · have h:=reciprocal_upper x eps he hx
   unfold Bound;grind
 · have hy:eps⁻¹< -x:=by
     by_cases hh:eps⁻¹< -x
     · exact hh
     · exfalso;apply hOut;unfold Bound;grind
   have h:=reciprocal_upper (-x) eps he hy
   have hxne:x≠0:=by grind
   have hcan:x*x⁻¹=1:=Field.mul_inv_cancel hxne
   have hcan':(-x)*(-x)⁻¹=1:=Field.mul_inv_cancel (by grind)
   have heq:(-x)⁻¹= -x⁻¹:=by grind
   rw[heq] at h
   unfold Bound;grind

theorem inverse_diverging (sup:SupExists (K:=K))(xs:Nat→K)(hOut:∀k,¬Bound ((k+1:Nat):K) (xs k)):
 Conv (fun k=>(xs k)⁻¹) 0:=by
 intro eps he
 obtain ⟨N,hN⟩:=arch_from_sup sup eps⁻¹
 refine ⟨N,?_⟩
 intro k hk
 have h1:=nat_le (K:=K) (show N≤k+1 by omega)
 have h:=inverse_outside_bound (xs k) ((k+1:Nat):K) eps he (by grind) (hOut k)
 unfold Bound at *
 grind

theorem roots_eventually_bounded (sup:SupExists (K:=K))(n:Nat)(cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))
 (hC:∀i,Conv (fun k=>cs k i) (c i))(hLead:c (Fin.last n)≠0):
 ∃B:K,0≤B∧∃N:Nat,∀k,N≤k→∀x,evalP n (cs k) x=0→Bound B x:=by
 by_cases h:∃B:K,0≤B∧∃N:Nat,∀k,N≤k→∀x,evalP n (cs k) x=0→Bound B x
 · exact h
 · exfalso
   have hBad:∀j:Nat,∃k:Nat,j≤k∧∃x,evalP n (cs k) x=0∧¬Bound ((j+1:Nat):K) x:=by
     intro j
     by_cases hh:∃k:Nat,j≤k∧∃x,evalP n (cs k) x=0∧¬Bound ((j+1:Nat):K) x
     · exact hh
     · exfalso
       apply h
       refine ⟨((j+1:Nat):K),nat_nonnegative (K:=K) _,j,?_⟩
       intro k hk x hx
       by_cases hB:Bound ((j+1:Nat):K) x
       · exact hB
       · exfalso;exact hh ⟨k,hk,x,hx,hB⟩
   let φ:Nat→Nat:=fun j=>Classical.choose (hBad j)
   have hφ:∀j,j≤φ j:=fun j=>(Classical.choose_spec (hBad j)).1
   let xs:Nat→K:=fun j=>Classical.choose (Classical.choose_spec (hBad j)).2
   have hx:∀j,evalP n (cs (φ j)) (xs j)=0∧¬Bound ((j+1:Nat):K) (xs j):=fun j=>Classical.choose_spec (Classical.choose_spec (hBad j)).2
   have hxne:∀j,xs j≠0:=by
     intro j hz
     have h:= (hx j).2
     rw[hz] at h
     have hN:=nat_nonnegative (K:=K) (j+1)
     unfold Bound at h
     grind
   have hInv:=inverse_diverging sup xs (fun j=>(hx j).2)
   have hConv:=conv_revP n (fun j=>cs (φ j)) c (fun j=>(xs j)⁻¹) 0
      (fun i=>conv_reindex_ge _ _ (hC i) φ hφ) hInv
   have hRev:∀j,revP n (cs (φ j)) (xs j)⁻¹=0:=by
     intro j
     rw[←reverse_identity n _ _ (hxne j),(hx j).1]
     grind
   have hZero:Conv (fun j=>revP n (cs (φ j)) (xs j)⁻¹) 0:=by
     have he:(fun j=>revP n (cs (φ j)) (xs j)⁻¹)=(fun _=>0):=by funext j;exact hRev j
     rw[he];exact conv_const 0
   have he:=conv_unique _ _ _ hConv hZero
   rw[reverse_at_zero] at he
   exact hLead he

theorem diff_uniform_near (sup:SupExists (K:=K))(n:Nat)(cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))
 (hC:∀i,Conv (fun k=>cs k i) (c i))(r eps:K)(he:0<eps):
 ∃δ:K,0<δ∧∃N:Nat,∀k,N≤k→∀x y,Bound δ (x-r)→Bound δ (y-r)→
   Bound eps (diffP n (cs k) x y-diffP n c r r):=by
 by_cases h:∃δ:K,0<δ∧∃N:Nat,∀k,N≤k→∀x y,Bound δ (x-r)→Bound δ (y-r)→
   Bound eps (diffP n (cs k) x y-diffP n c r r)
 · exact h
 · exfalso
   obtain ⟨ds,hPos,hD⟩:=positive_null_from_sup sup
   have hBad:∀j:Nat,∃k:Nat,j≤k∧∃x y,Bound (ds j) (x-r)∧Bound (ds j) (y-r)∧
       ¬Bound eps (diffP n (cs k) x y-diffP n c r r):=by
     intro j
     by_cases hh:∃k:Nat,j≤k∧∃x y,Bound (ds j) (x-r)∧Bound (ds j) (y-r)∧
       ¬Bound eps (diffP n (cs k) x y-diffP n c r r)
     · exact hh
     · exfalso;apply h
       refine ⟨ds j,hPos j,j,?_⟩
       intro k hk x y hx hy
       by_cases hb:Bound eps (diffP n (cs k) x y-diffP n c r r)
       · exact hb
       · exfalso;exact hh ⟨k,hk,x,y,hx,hy,hb⟩
   let φ:Nat→Nat:=fun j=>Classical.choose (hBad j)
   have hφ:∀j,j≤φ j:=fun j=>(Classical.choose_spec (hBad j)).1
   let xs:Nat→K:=fun j=>Classical.choose (Classical.choose_spec (hBad j)).2
   let ys:Nat→K:=fun j=>Classical.choose (Classical.choose_spec (Classical.choose_spec (hBad j)).2)
   have hProps:∀j,Bound (ds j) (xs j-r)∧Bound (ds j) (ys j-r)∧
       ¬Bound eps (diffP n (cs (φ j)) (xs j) (ys j)-diffP n c r r):=
     fun j=>Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hBad j)).2)
   have hx:=conv_by_bound xs ds r hD (fun j=>(hProps j).1)
   have hy:=conv_by_bound ys ds r hD (fun j=>(hProps j).2.1)
   have hConv:=conv_diffP n (fun j=>cs (φ j)) c xs ys r r (fun i=>conv_reindex_ge _ _ (hC i) φ hφ) hx hy
   obtain ⟨N,hN⟩:=hConv eps he
   exact (hProps N).2.2 (hN N (Nat.le_refl _))

theorem root_box_unique (n:Nat)(c:V (K:=K) (n+1))(r δ:K)
 (hD:∀x y,Bound δ (x-r)→Bound δ (y-r)→diffP n c x y≠0)
 (x y:K)(hx:evalP n c x=0)(hy:evalP n c y=0)(hxr:Bound δ (x-r))(hyr:Bound δ (y-r)):x=y:=by
 have h:=divided_difference n c x y
 rw[hx,hy] at h
 have hh:=hD x y hxr hyr
 have hcan:diffP n c x y*(diffP n c x y)⁻¹=1:=Field.mul_inv_cancel hh
 have h2:=congrArg (fun z=>z*(diffP n c x y)⁻¹) h
 grind

theorem eval_continuous (n:Nat)(c:V (K:=K) (n+1)):ScalarCont (evalP n c):=by
 intro xs x hx
 exact conv_evalP n (fun _=>c) c xs x (fun i=>conv_const (c i)) hx

theorem simple_root_box_stable (sup:SupExists (K:=K))(n:Nat)(cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))
 (hC:∀i,Conv (fun k=>cs k i) (c i))(r R:K)(hR:0<R)(hRoot:evalP n c r=0)(hSimple:diffP n c r r≠0):
 ∃ρ:K,0<ρ∧ρ≤R∧∃N:Nat,∀k,N≤k→
   (∃x,Bound ρ (x-r)∧evalP n (cs k) x=0)∧
   (∀x y,Bound ρ (x-r)→Bound ρ (y-r)→evalP n (cs k) x=0→evalP n (cs k) y=0→x=y)∧
   (∀x,Bound ρ (x-r)→diffP n (cs k) x x≠0):=by
 let a:=diffP n c r r
 let b:K:=@ite K (0<a) (Classical.propDecidable _) a (-a)
 have hb:0<b:=by unfold b;split <;> grind
 let eps:=b*(2:K)⁻¹
 have hi:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
 have he:0<eps:=OrderedRing.mul_pos hb hi
 have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he2:2*eps=b:=by unfold eps;grind
 obtain ⟨δ,hδ,N,hNear⟩:=diff_uniform_near sup n cs c hC r eps he
 obtain ⟨ρ,hρ,hρδ,hρR⟩:=SmartLiftedTouch.positive_small δ R hδ hR
 let η:=ρ*eps*(2:K)⁻¹
 have hη:0<η:=OrderedRing.mul_pos (OrderedRing.mul_pos hρ he) hi
 have hη2:2*η=ρ*eps:=by unfold η;grind
 have hAt:=conv_evalP n cs c (fun _=>r) r hC (conv_const r)
 rw[hRoot] at hAt
 obtain ⟨M,hM⟩:=hAt η hη
 refine ⟨ρ,hρ,hρR,max N M,?_⟩
 intro k hk
 have hδnear:∀x y,Bound ρ (x-r)→Bound ρ (y-r)→Bound eps (diffP n (cs k) x y-a):=by
   intro x y hx hy
   exact hNear k (by omega) x y (by unfold Bound at *;grind) (by unfold Bound at *;grind)
 have hD:∀x y,Bound ρ (x-r)→Bound ρ (y-r)→diffP n (cs k) x y≠0:=by
   intro x y hx hy hz
   have h:=hδnear x y hx hy
   rw[hz] at h
   unfold Bound at h
   unfold b at he2
   split at he2 <;> grind
 have hrr:Bound ρ (r-r):=by unfold Bound;grind
 have hrl:Bound ρ (r-ρ-r):=by unfold Bound;grind
 have hru:Bound ρ (r+ρ-r):=by unfold Bound;grind
 have hVal:=hM k (by omega)
 have hDl:=hδnear (r-ρ) r hrl hrr
 have hDu:=hδnear (r+ρ) r hru hrr
 have hEl:=divided_difference n (cs k) (r-ρ) r
 have hEu:=divided_difference n (cs k) (r+ρ) r
 have hExist:∃x,Bound ρ (x-r)∧evalP n (cs k) x=0:=by
   by_cases ha:0<a
   · have hbEq:b=a:=by unfold b;rw[if_pos ha]
     have hLowL:eps≤diffP n (cs k) (r-ρ) r:=by unfold Bound at hDl;grind
     have hLowU:eps≤diffP n (cs k) (r+ρ) r:=by unfold Bound at hDu;grind
     have hL:=OrderedRing.mul_le_mul_of_nonneg_left hLowL (Std.le_of_lt hρ)
     have hU:=OrderedRing.mul_le_mul_of_nonneg_left hLowU (Std.le_of_lt hρ)
     have hNeg:evalP n (cs k) (r-ρ)<0:=by unfold Bound at hVal;grind
     have hPos:0<evalP n (cs k) (r+ρ):=by unfold Bound at hVal;grind
     obtain ⟨x,hxL,hxU,hx⟩:=ivt sup (evalP n (cs k)) (eval_continuous n (cs k)) (r-ρ) (r+ρ) (by grind) hNeg hPos
     exact ⟨x,by unfold Bound;grind,hx⟩
   · have hbEq:b= -a:=by unfold b;rw[if_neg ha]
     have hHighL:diffP n (cs k) (r-ρ) r≤ -eps:=by unfold Bound at hDl;grind
     have hHighU:diffP n (cs k) (r+ρ) r≤ -eps:=by unfold Bound at hDu;grind
     have hL:=OrderedRing.mul_le_mul_of_nonneg_left hHighL (Std.le_of_lt hρ)
     have hU:=OrderedRing.mul_le_mul_of_nonneg_left hHighU (Std.le_of_lt hρ)
     have hPos:0<evalP n (cs k) (r-ρ):=by unfold Bound at hVal;grind
     have hNeg:evalP n (cs k) (r+ρ)<0:=by unfold Bound at hVal;grind
     let f:K→K:=fun x=> -evalP n (cs k) x
     have hCont:ScalarCont f:=by intro xs x hx;exact conv_neg _ _ (eval_continuous n (cs k) xs x hx)
     obtain ⟨x,hxL,hxU,hx⟩:=ivt sup f hCont (r-ρ) (r+ρ) (by grind) (by unfold f;grind) (by unfold f;grind)
     unfold f at hx
     exact ⟨x,by unfold Bound;grind,by grind⟩
 exact ⟨hExist,fun x y hx hy hX hY=>root_box_unique n (cs k) r ρ hD x y hX hY hx hy,fun x hx=>hD x x hx hx⟩

theorem finite_eventually {m:Nat}(P:Fin m→Nat→Prop)
 (h:∀i,∃N:Nat,∀k,N≤k→P i k):∃N:Nat,∀k,N≤k→∀i,P i k:=by
 induction m with
 |zero=>exact ⟨0,fun _ _ i=>Fin.elim0 i⟩
 |succ m ih=>
   obtain ⟨N,hN⟩:=ih (fun i=>P i.castSucc) (fun i=>h i.castSucc)
   obtain ⟨M,hM⟩:=h (Fin.last m)
   refine ⟨max N M,?_⟩
   intro k hk i
   refine Fin.lastCases (motive:=fun i=>P i k) ?_ ?_ i
   · exact hM k (by omega)
   · intro i;exact hN k (by omega) i

theorem finite_radius {m:Nat}(P:Fin m→K→Prop)
 (h:∀i,∃δ:K,0<δ∧P i δ)(hMono:∀i a b,0<a→a≤b→P i b→P i a):
 ∃δ:K,0<δ∧∀i,P i δ:=by
 induction m with
 |zero=>exact ⟨1,by grind,fun i=>Fin.elim0 i⟩
 |succ m ih=>
   obtain ⟨a,ha,hA⟩:=ih (fun i=>P i.castSucc) (fun i=>h i.castSucc) (fun i=>hMono i.castSucc)
   obtain ⟨b,hb,hB⟩:=h (Fin.last m)
   obtain ⟨δ,hδ,hδa,hδb⟩:=SmartLiftedTouch.positive_small a b ha hb
   refine ⟨δ,hδ,?_⟩
   intro i
   refine Fin.lastCases (motive:=fun i=>P i δ) ?_ ?_ i
   · exact hMono _ _ _ hδ hδb hB
   · intro i;exact hMono _ _ _ hδ hδa (hA i)

theorem separated_radius {m:Nat}(r:V (K:=K) m)(hInj:∀i j,r i=r j→i=j):
 ∃δ:K,0<δ∧∀i j x,Bound δ (x-r i)→Bound δ (x-r j)→i=j:=by
 let P:Fin m→Fin m→K→Prop:=fun i j δ=>∀x,Bound δ (x-r i)→Bound δ (x-r j)→i=j
 have hPair:∀i j,∃δ:K,0<δ∧P i j δ:=by
   intro i j
   by_cases he:i=j
   · exact ⟨1,by grind,fun _ _ _=>he⟩
   · have hneq:r i≠r j:=fun h=>he (hInj i j h)
     let a:K:=@ite K (r i<r j) (Classical.propDecidable _) (r j-r i) (r i-r j)
     have ha:0<a:=by unfold a;split <;> grind
     let δ:=a*(4:K)⁻¹
     have hInv:0<(4:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
     have hδ:0<δ:=OrderedRing.mul_pos ha hInv
     have hcan:(4:K)*(4:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have hδ4:4*δ=a:=by unfold δ;grind
     refine ⟨δ,hδ,?_⟩
     intro x hx hy
     exfalso
     unfold Bound at hx hy
     unfold a at hδ4
     split at hδ4 <;> grind
 have hMono:∀i j a b,0<a→a≤b→P i j b→P i j a:=by
   intro i j a b ha hab h x hx hy
   exact h x (by unfold Bound at *;grind) (by unfold Bound at *;grind)
 have hRow:∀i,∃δ:K,0<δ∧∀j,P i j δ:=fun i=>finite_radius (P i) (hPair i) (hMono i)
 have hRowMono:∀i a b,0<a→a≤b→(∀j,P i j b)→∀j,P i j a:=fun i a b ha hab h j=>hMono i j a b ha hab (h j)
 obtain ⟨δ,hδ,h⟩:=finite_radius (fun i δ=>∀j,P i j δ) hRow hRowMono
 exact ⟨δ,hδ,fun i j=>h i j⟩

theorem roots_near_base {m:Nat}(sup:SupExists (K:=K))(n:Nat)(cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))
 (hC:∀i,Conv (fun k=>cs k i) (c i))(hLead:c (Fin.last n)≠0)
 (r ρ:V (K:=K) m)(hρ:∀i,0<ρ i)(hRoots:∀x,evalP n c x=0↔∃i,x=r i):
 ∃N:Nat,∀k,N≤k→∀x,evalP n (cs k) x=0→∃i,Bound (ρ i) (x-r i):=by
 obtain ⟨B,hB,N0,hBound⟩:=roots_eventually_bounded sup n cs c hC hLead
 by_cases h:∃N:Nat,∀k,N≤k→∀x,evalP n (cs k) x=0→∃i,Bound (ρ i) (x-r i)
 · exact h
 · exfalso
   have hBad:∀j:Nat,∃k:Nat,max j N0≤k∧∃x,evalP n (cs k) x=0∧∀i,¬Bound (ρ i) (x-r i):=by
     intro j
     by_cases hh:∃k:Nat,max j N0≤k∧∃x,evalP n (cs k) x=0∧∀i,¬Bound (ρ i) (x-r i)
     · exact hh
     · exfalso;apply h
       refine ⟨max j N0,?_⟩
       intro k hk x hx
       by_cases hNear:∃i,Bound (ρ i) (x-r i)
       · exact hNear
       · exfalso;exact hh ⟨k,hk,x,hx,fun i hi=>hNear ⟨i,hi⟩⟩
   let φ:Nat→Nat:=fun j=>Classical.choose (hBad j)
   have hφ:∀j,max j N0≤φ j:=fun j=>(Classical.choose_spec (hBad j)).1
   let xs:Nat→K:=fun j=>Classical.choose (Classical.choose_spec (hBad j)).2
   have hx:∀j,evalP n (cs (φ j)) (xs j)=0∧∀i,¬Bound (ρ i) (xs j-r i):=
      fun j=>Classical.choose_spec (Classical.choose_spec (hBad j)).2
   have hBnd:∀j,Bound B (xs j):=fun j=>hBound (φ j) (Nat.le_trans (Nat.le_max_right _ _) (hφ j)) (xs j) (hx j).1
   obtain ⟨x,ψ,hψ,hConv⟩:=scalar_bw_from_sup sup xs ⟨B,hB,hBnd⟩
   have hφ':∀j,j≤φ (ψ j):=fun j=>Nat.le_trans (increasing_ge ψ hψ j) (Nat.le_trans (Nat.le_max_left _ _) (hφ (ψ j)))
   have hpC:∀i,Conv (fun j=>cs (φ (ψ j)) i) (c i):=fun i=>conv_reindex_ge _ _ (hC i) (fun j=>φ (ψ j)) hφ'
   have hE:=conv_evalP n (fun j=>cs (φ (ψ j))) c (fun j=>xs (ψ j)) x hpC hConv
   have hZero:Conv (fun j=>evalP n (cs (φ (ψ j))) (xs (ψ j))) 0:=by
     have he:(fun j=>evalP n (cs (φ (ψ j))) (xs (ψ j)))=(fun _=>0):=by funext j;exact (hx (ψ j)).1
     rw[he];exact conv_const 0
   have hRoot:=conv_unique _ _ _ hE hZero
   obtain ⟨i,hi⟩:=(hRoots x).mp hRoot
   rw[hi] at hConv
   obtain ⟨N,hN⟩:=hConv (ρ i) (hρ i)
   exact (hx (ψ N)).2 i (hN N (Nat.le_refl _))

def RootListExact {n m:Nat}(c:V (K:=K) (n+1))(r:V (K:=K) m):Prop:=
 (∀i j,r i=r j→i=j)∧(∀x,evalP n c x=0↔∃i,x=r i)∧(∀i,diffP n c (r i) (r i)≠0)

theorem exact_real_root_count_stable {m:Nat}(sup:SupExists (K:=K))(n:Nat)
 (cs:Nat→V (K:=K) (n+1))(c:V (K:=K) (n+1))(hC:∀i,Conv (fun k=>cs k i) (c i))
 (hLead:c (Fin.last n)≠0)(r:V (K:=K) m)(hRoots:RootListExact c r):
 ∃N:Nat,∀k,N≤k→∃s:V (K:=K) m,RootListExact (cs k) s:=by
 obtain ⟨R,hR,hSep⟩:=separated_radius r hRoots.1
 have hLocal:∀i,∃ρ:K,0<ρ∧ρ≤R∧∃N:Nat,∀k,N≤k→
    (∃x,Bound ρ (x-r i)∧evalP n (cs k) x=0)∧
    (∀x y,Bound ρ (x-r i)→Bound ρ (y-r i)→evalP n (cs k) x=0→evalP n (cs k) y=0→x=y)∧
    (∀x,Bound ρ (x-r i)→diffP n (cs k) x x≠0):=by
   intro i
   exact simple_root_box_stable sup n cs c hC (r i) R hR ((hRoots.2.1 _).mpr ⟨i,rfl⟩) (hRoots.2.2 i)
 let ρ:V (K:=K) m:=fun i=>Classical.choose (hLocal i)
 have hρ:∀i,0<ρ i:=fun i=>(Classical.choose_spec (hLocal i)).1
 have hρR:∀i,ρ i≤R:=fun i=>(Classical.choose_spec (hLocal i)).2.1
 let P:Fin m→Nat→Prop:=fun i k=>
    (∃x,Bound (ρ i) (x-r i)∧evalP n (cs k) x=0)∧
    (∀x y,Bound (ρ i) (x-r i)→Bound (ρ i) (y-r i)→evalP n (cs k) x=0→evalP n (cs k) y=0→x=y)∧
    (∀x,Bound (ρ i) (x-r i)→diffP n (cs k) x x≠0)
 have hP:∀i,∃N:Nat,∀k,N≤k→P i k:=fun i=>(Classical.choose_spec (hLocal i)).2.2
 obtain ⟨N,hN⟩:=finite_eventually P hP
 obtain ⟨M,hM⟩:=roots_near_base sup n cs c hC hLead r ρ hρ hRoots.2.1
 refine ⟨max N M,?_⟩
 intro k hk
 have hLoc:=hN k (by omega)
 let s:V (K:=K) m:=fun i=>Classical.choose (hLoc i).1
 have hs:∀i,Bound (ρ i) (s i-r i)∧evalP n (cs k) (s i)=0:=fun i=>Classical.choose_spec (hLoc i).1
 refine ⟨s,?_,?_,?_⟩
 · intro i j he
   have hi:Bound R (s i-r i):=by have h:=(hs i).1;have hr:=hρR i;unfold Bound at *;grind
   have hj:Bound R (s i-r j):=by
     rw[he]
     have h:=(hs j).1
     have hr:=hρR j
     unfold Bound at *
     grind
   exact hSep i j (s i) hi hj
 · intro x
   constructor
   · intro hx
     obtain ⟨i,hi⟩:=hM k (by omega) x hx
     exact ⟨i,(hLoc i).2.1 x (s i) hi (hs i).1 hx (hs i).2⟩
   · intro hx
     obtain ⟨i,hi⟩:=hx
     rw[hi];exact (hs i).2
 · intro i;exact (hLoc i).2.2 (s i) (hs i).1

theorem exact_real_root_count_open {m:Nat}(sup:SupExists (K:=K))(n:Nat)
 (c:V (K:=K) (n+1))(hLead:c (Fin.last n)≠0)(r:V (K:=K) m)(hRoots:RootListExact c r):
 ∃δ:K,0<δ∧∀p:V (K:=K) (n+1),(∀i,Bound δ (p i-c i))→∃s:V (K:=K) m,RootListExact p s:=by
 by_cases h:∃δ:K,0<δ∧∀p:V (K:=K) (n+1),(∀i,Bound δ (p i-c i))→∃s:V (K:=K) m,RootListExact p s
 · exact h
 · exfalso
   obtain ⟨ds,hPos,hD⟩:=positive_null_from_sup sup
   have hBad:∀k,∃p:V (K:=K) (n+1),(∀i,Bound (ds k) (p i-c i))∧¬∃s:V (K:=K) m,RootListExact p s:=by
     intro k
     by_cases hh:∃p:V (K:=K) (n+1),(∀i,Bound (ds k) (p i-c i))∧¬∃s:V (K:=K) m,RootListExact p s
     · exact hh
     · exfalso;apply h
       refine ⟨ds k,hPos k,?_⟩
       intro p hp
       by_cases hR:∃s:V (K:=K) m,RootListExact p s
       · exact hR
       · exfalso;exact hh ⟨p,hp,hR⟩
   let cs:Nat→V (K:=K) (n+1):=fun k=>Classical.choose (hBad k)
   have hC:∀i,Conv (fun k=>cs k i) (c i):=fun i=>conv_by_bound _ ds _ hD (fun k=>(Classical.choose_spec (hBad k)).1 i)
   obtain ⟨N,hN⟩:=exact_real_root_count_stable sup n cs c hC hLead r hRoots
   exact (Classical.choose_spec (hBad N)).2 (hN N (Nat.le_refl _))

end KenyonRealRootStability
#print axioms KenyonRealRootStability.divided_difference
#print axioms KenyonRealRootStability.reverse_identity
#print axioms KenyonRealRootStability.reverse_at_zero
#print axioms KenyonRealRootStability.conv_pow
#print axioms KenyonRealRootStability.conv_evalP
#print axioms KenyonRealRootStability.conv_diffP
#print axioms KenyonRealRootStability.conv_revP
#print axioms KenyonRealRootStability.conv_unique
#print axioms KenyonRealRootStability.conv_reindex_ge
#print axioms KenyonRealRootStability.conv_by_bound
#print axioms KenyonRealRootStability.continuous_local_from_seq
#print axioms KenyonRealRootStability.ivt

#print axioms KenyonRealRootStability.reciprocal_upper
#print axioms KenyonRealRootStability.inverse_outside_bound
#print axioms KenyonRealRootStability.inverse_diverging
#print axioms KenyonRealRootStability.roots_eventually_bounded

#print axioms KenyonRealRootStability.diff_uniform_near
#print axioms KenyonRealRootStability.root_box_unique
#print axioms KenyonRealRootStability.eval_continuous
#print axioms KenyonRealRootStability.simple_root_box_stable

#print axioms KenyonRealRootStability.finite_eventually
#print axioms KenyonRealRootStability.finite_radius
#print axioms KenyonRealRootStability.separated_radius
#print axioms KenyonRealRootStability.roots_near_base
#print axioms KenyonRealRootStability.exact_real_root_count_stable
#print axioms KenyonRealRootStability.exact_real_root_count_open
