import SmartNetworkSequential
namespace SmartNetworkRigid
open Lean.Grind SmartTight SmartNetwork SmartNetworkCriterion SmartNetworkCompact SmartNetworkFeasible
section Field
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def norm2 {d:Nat}(v:Vec (K:=K) d):K:=dot v v
def addV {d:Nat}(u v:Vec (K:=K) d):Vec (K:=K) d:=fun i=>u i+v i
def subV {d:Nat}(u v:Vec (K:=K) d):Vec (K:=K) d:=fun i=>u i-v i
def scaleV {d:Nat}(c:K)(v:Vec (K:=K) d):Vec (K:=K) d:=fun i=>c*v i
theorem norm_nonneg {d:Nat}(v:Vec (K:=K) d):0≤norm2 v:=dot_nonneg v
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dot_sub {d:Nat}(x y z:Vec (K:=K) d):dot (subV x y) z=dot x z-dot y z:=by
 unfold subV dot;rw[←sum_sub];congr 1;funext i;grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem norm_add {d:Nat}(u v:Vec (K:=K) d):norm2 (addV u v)=norm2 u+2*dot u v+norm2 v:=by
 unfold norm2 addV
 rw[dot_add,dot_symm u (fun i=>u i+v i),dot_add,dot_symm v (fun i=>u i+v i),dot_add,dot_symm v u]
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem norm_sub {d:Nat}(u v:Vec (K:=K) d):norm2 (subV u v)=norm2 u-2*dot u v+norm2 v:=by
 unfold norm2
 rw[dot_sub,dot_symm u (subV u v),dot_sub,dot_symm v (subV u v),dot_sub,dot_symm v u]
 grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem norm_scale {d:Nat}(c:K)(v:Vec (K:=K) d):norm2 (scaleV c v)=c*c*norm2 v:=by
 unfold norm2 scaleV;rw[dot_scale,dot_symm v (fun i=>c*v i),dot_scale];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dist_norm {d:Nat}(u v:Vec (K:=K) d):distSq u v=norm2 (subV u v):=rfl
theorem cauchy_square {d:Nat}(u v:Vec (K:=K) d):dot u v*dot u v≤norm2 u*norm2 v:=by
 have hv:=norm_nonneg v
 by_cases he:norm2 v=0
 · have hzero:∀i,v i=0:=dot_definite v he
   have hv0:v=(fun _=>0):=funext hzero
   rw[he]
   have hdot:dot u v=0:=by rw[hv0,dot_zeros]
   rw[hdot];grind
 · let t:=dot u v/norm2 v
   have hvp:0<norm2 v:=by grind
   have hn:=norm_nonneg (subV u (scaleV t v))
   rw[norm_sub,norm_scale] at hn
   have heq:dot u (scaleV t v)=t*dot u v:=by unfold scaleV;rw[dot_symm,dot_scale,dot_symm]
   rw[heq] at hn
   have ht:t*norm2 v=dot u v:=by unfold t;grind
   have hprod:=OrderedRing.mul_nonneg hn (by grind:0≤norm2 v)
   have h1:(norm2 u-2*(t*dot u v)+t*t*norm2 v)*norm2 v=norm2 u*norm2 v-dot u v*dot u v:=by
     calc
       _=norm2 u*norm2 v-2*(t*norm2 v)*dot u v+(t*norm2 v)*(t*norm2 v):=by grind
       _=_:=by rw[ht];grind
   rw[h1] at hprod
   grind
theorem sum_norm_bound {d:Nat}(u v:Vec (K:=K) d):norm2 (addV u v)≤2*norm2 u+2*norm2 v:=by
 have hn:=norm_nonneg (subV u v)
 rw[norm_sub] at hn
 rw[norm_add];grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem square_difference_dot {d:Nat}(u v:Vec (K:=K) d):
 norm2 u-norm2 v=dot (subV u v) (addV u v):=by
 unfold addV
 rw[dot_symm,dot_add,dot_symm u (subV u v),dot_sub,dot_symm v (subV u v),dot_sub,dot_symm v u]
 unfold norm2
 grind
theorem square_mono (x y:K)(hx:0≤x)(hxy:x≤y):x*x≤y*y:=by
 have hm:=OrderedRing.mul_nonneg (by grind:0≤y-x) (by grind:0≤y+x)
 grind
theorem norm_mixed_bound {d:Nat}(u m:Vec (K:=K) d)(c V k B:K)
 (hV:0≤V)(hk:0≤k)(_hB:0≤B)(hm:norm2 m≤B)(hc:c*c*B≤k*V):
 norm2 (addV u (scaleV c m))≤(1+k)*(norm2 u+V):=by
 let U:=norm2 u
 let M:=norm2 m
 let t:=dot u m
 have hU:0≤U:=norm_nonneg u
 have hM:0≤M:=norm_nonneg m
 have hcs:t*t≤U*M:=cauchy_square u m
 have hcc:=sq_nonneg c
 have h1:=OrderedRing.mul_le_mul_of_nonneg_left hcs hcc
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left hm hcc
 have h3:=OrderedRing.mul_le_mul_of_nonneg_left h2 hU
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left hc hU
 have hct:(c*t)*(c*t)≤k*V*U:=by change c*c*M≤c*c*B at h2;grind
 have hK:=OrderedRing.mul_nonneg hk hU
 have hsum:0≤V+k*U:=by grind
 have hsq:=sq_nonneg (V-k*U)
 have hc2:=sq_le_sign (2*c*t) (V+k*U) hsum (by grind)
 have hM2:c*c*M≤k*V:=by grind
 have hnorm:=norm_add u (scaleV c m)
 rw[norm_scale] at hnorm
 have hh:dot u (scaleV c m)=c*t:=by unfold scaleV t;rw[dot_symm,dot_scale,dot_symm]
 rw[hh] at hnorm
 change norm2 (addV u (scaleV c m))=U+2*(c*t)+c*c*M at hnorm
 change norm2 (addV u (scaleV c m))≤(1+k)*(U+V)
 grind
noncomputable def squash {d:Nat}(δ:K)(m v:Vec (K:=K) d):Vec (K:=K) d:=
 scaleV (1+δ*norm2 v)⁻¹ m
theorem squash_pair_bound {d:Nat}(δ B:K)(hδ:0<δ)(hB:0≤B)(hsmall:4*δ*B≤1)
 (m m' v v':Vec (K:=K) d)(hm':norm2 m'≤B)(hvv:norm2 v'≤norm2 v):
 distSq (squash δ m v) (squash δ m' v')≤(distSq m m'+distSq v v')/(1+δ*norm2 v):=by
 let u:=subV m m'
 let w:=subV v v'
 let D:=norm2 v
 let D':=norm2 v'
 let U:=norm2 u
 let V:=norm2 w
 let S:=norm2 (addV v v')
 let A:=1+δ*D
 let A':=1+δ*D'
 have hD:0≤D:=norm_nonneg v
 have hD':0≤D':=norm_nonneg v'
 have hU:0≤U:=norm_nonneg u
 have hV:0≤V:=norm_nonneg w
 have hS:0≤S:=norm_nonneg _
 have hδD:=OrderedRing.mul_nonneg (by grind:0≤δ) hD
 have hδD':=OrderedRing.mul_nonneg (by grind:0≤δ) hD'
 have hA:0<A:=by unfold A;grind
 have hA':0<A':=by unfold A';grind
 have hA1:1≤A:=by unfold A;grind
 have hA'1:1≤A':=by unfold A';grind
 let t:=δ/A'
 have ht:0<t:=positive_div _ _ hδ hA'
 have hteq:t*A'=δ:=by unfold t;grind
 have htle:t≤δ:=by
   have hh:=OrderedRing.mul_le_mul_of_nonneg_left hA'1 (by grind:0≤t)
   grind
 have ht2:=square_mono t δ (by grind) htle
 have hdiff:(D-D')*(D-D')≤V*S:=by
   have h:=cauchy_square w (addV v v')
   have hh:=square_difference_dot v v'
   change dot w (addV v v')*dot w (addV v v')≤V*S at h
   change D-D'=dot w (addV v v') at hh
   rw[←hh] at h
   exact h
 have hS4:S≤4*D:=by have h:=sum_norm_bound v v';change S≤2*D+2*D' at h;change D'≤D at hvv;grind
 let c:=t*(D'-D)
 let k:=4*δ*δ*B*D
 have htmp:=OrderedRing.mul_nonneg hV hS
 have hδ2:=sq_nonneg δ
 have hdiff2:=sq_nonneg (D-D')
 have hmul1:=OrderedRing.mul_le_mul_of_nonneg_right ht2 hdiff2
 have hmul2:=OrderedRing.mul_le_mul_of_nonneg_left hdiff hδ2
 have hmul3:=OrderedRing.mul_le_mul_of_nonneg_left hS4 hV
 have hmul4:=OrderedRing.mul_le_mul_of_nonneg_left hmul3 hδ2
 have hmul5:=OrderedRing.mul_le_mul_of_nonneg_right hmul1 hB
 have hmul6:=OrderedRing.mul_le_mul_of_nonneg_right hmul2 hB
 have hmul7:=OrderedRing.mul_le_mul_of_nonneg_right hmul4 hB
 have hcc:c*c*B≤k*V:=by unfold c k;grind
 have hk:0≤k:=by
   have hh:=OrderedRing.mul_nonneg hδ2 hB
   have hh':=OrderedRing.mul_nonneg hh hD
   have h4:=OrderedRing.mul_nonneg (by grind:0≤(4:K)) hh'
   unfold k;grind
 have hnorm:=norm_mixed_bound u m' c V k B hV hk hB hm' hcc
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hsmall hδD
 have hkle:k≤δ*D:=by unfold k;grind
 have hUV:0≤U+V:=by grind
 have hmul':=OrderedRing.mul_le_mul_of_nonneg_right (a:=1+k) (b:=A) (by unfold A;grind) hUV
 have hnorm':norm2 (addV u (scaleV c m'))≤A*(U+V):=by grind
 have heq:subV (squash δ m v) (squash δ m' v')=scaleV A⁻¹ (addV u (scaleV c m')):=by
   funext i
   unfold squash subV scaleV addV u c
   change A⁻¹*m i-(A')⁻¹*m' i=A⁻¹*(m i-m' i+t*(D'-D)*m' i)
   have hAA':A'-A=δ*(D'-D):=by unfold A A';grind
   have hc':t*(D'-D)=1-A/A':=by unfold t;grind
   -- sign actually (A'-A)/A' = 1-A/A'
   rw[hc'];grind
 rw[dist_norm,heq,norm_scale]
 have hi:=positive_inv A hA
 have hi2:=sq_nonneg A⁻¹
 have hfinal:=OrderedRing.mul_le_mul_of_nonneg_left hnorm' hi2
 have hEq:A⁻¹*A⁻¹*(A*(U+V))=(U+V)/A:=by grind
 rw[hEq] at hfinal
 rw[dist_norm m m',dist_norm v v']
 exact hfinal
#print axioms SmartNetworkRigid.squash_pair_bound
def midpoint {d:Nat}(u v:Vec (K:=K) d):Vec (K:=K) d:=scaleV (1/2) (addV u v)
def halfdiff {d:Nat}(u v:Vec (K:=K) d):Vec (K:=K) d:=scaleV (1/2) (subV u v)
theorem midpoint_pair_dist {d:Nat}(u v u' v':Vec (K:=K) d):
 distSq (midpoint u v) (midpoint u' v')+distSq (halfdiff u v) (halfdiff u' v')=(distSq u u'+distSq v v')/2:=by
 unfold distSq
 rw[←sum_add,←sum_add]
 have he:(fun i=>(midpoint u v i-midpoint u' v' i)*(midpoint u v i-midpoint u' v' i)+(halfdiff u v i-halfdiff u' v' i)*(halfdiff u v i-halfdiff u' v' i))=
   (fun i=>(1/2)*((u i-u' i)*(u i-u' i)+(v i-v' i)*(v i-v' i))):=by
   funext i;unfold midpoint halfdiff scaleV addV subV;grind
 rw[he,sumV_mul_left];grind
theorem halfdiff_nonzero {d:Nat}(u v:Vec (K:=K) d)(h:u≠v):0<norm2 (halfdiff u v):=by
 have hn:=norm_nonneg (halfdiff u v)
 by_cases hp:0<norm2 (halfdiff u v)
 · exact hp
 · have he:norm2 (halfdiff u v)=0:=by grind
   have hz:=dot_definite _ he
   exfalso;apply h
   funext i
   have hh:=hz i
   unfold halfdiff scaleV subV at hh
   grind
theorem squash_bound_both {d:Nat}(δ B:K)(hδ:0<δ)(hB:0≤B)(hsmall:4*δ*B≤1)
 (m m' v v':Vec (K:=K) d)(hm:norm2 m≤B)(hm':norm2 m'≤B):
 distSq (squash δ m v) (squash δ m' v')≤distSq m m'+distSq v v':=by
 by_cases h:norm2 v'≤norm2 v
 · have hh:=squash_pair_bound δ B hδ hB hsmall m m' v v' hm' h
   let Q:=distSq m m'+distSq v v'
   let A:=1+δ*norm2 v
   have hn:0≤Q:=by unfold Q;have:=distSq_nonneg m m';have:=distSq_nonneg v v';grind
   have hA:1≤A:=by unfold A;have hm:=OrderedRing.mul_nonneg (by grind:0≤δ) (norm_nonneg v);grind
   have hAp:0<A:=by grind
   have hi:=positive_inv A hAp
   have heq:(Q/A)*A=Q:=by grind
   have hQ:0≤Q/A:=by have:=OrderedRing.mul_nonneg hn (by grind:0≤A⁻¹);grind
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hA hQ
   change distSq (squash δ m v) (squash δ m' v')≤Q/A at hh
   change distSq (squash δ m v) (squash δ m' v')≤Q
   grind
 · rw[distSymm (squash δ m v),distSymm m m',distSymm v v']
   have hh:=squash_pair_bound δ B hδ hB hsmall m' m v' v hm (by grind)
   let Q:=distSq m' m+distSq v' v
   let A:=1+δ*norm2 v'
   have hn:0≤Q:=by unfold Q;have:=distSq_nonneg m' m;have:=distSq_nonneg v' v;grind
   have hA:1≤A:=by unfold A;have hm:=OrderedRing.mul_nonneg (by grind:0≤δ) (norm_nonneg v');grind
   have hAp:0<A:=by grind
   have hi:=positive_inv A hAp
   have heq:(Q/A)*A=Q:=by grind
   have hQ:0≤Q/A:=by have:=OrderedRing.mul_nonneg hn (by grind:0≤A⁻¹);grind
   have hmul:=OrderedRing.mul_le_mul_of_nonneg_left hA hQ
   change distSq (squash δ m' v') (squash δ m v)≤Q/A at hh
   change distSq (squash δ m' v') (squash δ m v)≤Q
   grind
theorem squash_uniform_strict {d:Nat}(δ B mu:K)(hδ:0<δ)(hB:0≤B)(hsmall:4*δ*B≤1)(hmu:0<mu)
 (m m' v v':Vec (K:=K) d)(hm:norm2 m≤B)(hm':norm2 m'≤B)
 (hv:mu≤norm2 v)(hv':mu≤norm2 v'):
 distSq (squash δ m v) (squash δ m' v')≤(distSq m m'+distSq v v')/(1+δ*mu):=by
 let R:=1+δ*mu
 have hR:0<R:=by unfold R;have:=OrderedRing.mul_pos hδ hmu;grind
 have helper:∀Q D:K,0≤Q→mu≤D→Q/(1+δ*D)≤Q/R:=by
   intro Q D hQ hD
   let A:=1+δ*D
   have hA:0<A:=by unfold A;have:=OrderedRing.mul_pos hδ (by grind:0<D);grind
   have hAR:R≤A:=by unfold A R;have:=OrderedRing.mul_le_mul_of_nonneg_left hD (by grind:0≤δ);grind
   have hqA:0≤Q/A:=by have:=positive_inv A hA;have:=OrderedRing.mul_nonneg hQ (by grind:0≤A⁻¹);grind
   have heq:(Q/A)*A=Q:=by grind
   have hm:=OrderedRing.mul_le_mul_of_nonneg_left hAR hqA
   have hle:(Q/A)*R≤Q:=by grind
   have hh:=OrderedRing.mul_le_mul_of_nonneg_right hle (by have:=positive_inv R hR;grind:0≤R⁻¹)
   have he:(Q/A)*R*R⁻¹=Q/A:=by grind
   rw[he] at hh
   change Q/A≤Q/R
   exact (by simpa only[Field.div_eq_mul_inv] using hh)
 by_cases h:norm2 v'≤norm2 v
 · have hh:=squash_pair_bound δ B hδ hB hsmall m m' v v' hm' h
   have hQ:0≤distSq m m'+distSq v v':=by have:=distSq_nonneg m m';have:=distSq_nonneg v v';grind
   have hbound:=helper _ _ hQ hv
   change distSq (squash δ m v) (squash δ m' v')≤(distSq m m'+distSq v v')/R
   grind
 · rw[distSymm (squash δ m v),distSymm m m',distSymm v v']
   have hh:=squash_pair_bound δ B hδ hB hsmall m' m v' v hm (by grind)
   have hQ:0≤distSq m' m+distSq v' v:=by have:=distSq_nonneg m' m;have:=distSq_nonneg v' v;grind
   have hbound:=helper _ _ hQ hv'
   change distSq (squash δ m' v') (squash δ m v)≤(distSq m' m+distSq v' v)/R
   grind
#print axioms SmartNetworkRigid.squash_uniform_strict
def GlobalLip {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)(L:K):Prop:=
 ∀y z,U y→U z→distSq (f y) (f z)≤L*L*distSq y z
def LocalLip {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)(x:Vec (K:=K) n)(c:K):Prop:=
 ∃r:K,0<r∧∀y z,U y→U z→distSq y x<r*r→distSq z x<r*r→distSq (f y) (f z)≤c*c*distSq y z
def ExactLip {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)(x:Vec (K:=K) n)(L:K):Prop:=
 0≤L∧(∀c,L<c→LocalLip U f x c)∧∀c,0≤c→LocalLip U f x c→L≤c
theorem local_lip_mono {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (x:Vec (K:=K) n)(c d':K)(hc:0≤c)(hcd:c≤d')(h:LocalLip U f x c):LocalLip U f x d':=by
 obtain ⟨r,hr,h'⟩:=h
 refine ⟨r,hr,?_⟩
 intro y z hy hz hry hrz
 have hh:=h' y z hy hz hry hrz
 have hsq:=square_mono c d' hc hcd
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hsq (distSq_nonneg y z)
 grind
theorem exact_lip_exists [CompleteOrder K] {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (L:K)(hL:0≤L)(hG:GlobalLip U f L)(x:Vec (K:=K) n):∃c,ExactLip U f x c:=by
 let P:K→Prop:=fun t=>∃c,0≤c∧LocalLip U f x c∧t= -c
 have hne:P (-L):=⟨L,hL,⟨1,by grind,fun y z hy hz _ _=>hG y z hy hz⟩,rfl⟩
 have hbound:∀t,P t→t≤0:=by rintro t ⟨c,hc,_,he⟩;grind
 obtain ⟨s,hs,hmin⟩:=CompleteOrder.supremum P ⟨_,hne⟩ ⟨0,hbound⟩
 let c:= -s
 have hcn:0≤c:=by have:=hmin 0 hbound;unfold c;grind
 refine ⟨c,hcn,?_,?_⟩
 · intro k hk
   by_cases hh:∃t,P t∧ -k<t
   · obtain ⟨t,⟨b,hb,hbL,ht⟩,hkt⟩:=hh
     exact local_lip_mono U f x b k hb (by grind) hbL
   · have hlow:∀t,P t→t≤ -k:=by
       intro t ht
       by_cases h:t≤ -k
       · exact h
       · exact False.elim (hh ⟨t,ht,by grind⟩)
     have h:=hmin (-k) hlow
     unfold c at hk;grind
 · intro k hk hlocal
   have hh:=hs (-k) ⟨k,hk,hlocal,rfl⟩
   unfold c;grind
theorem exact_upper {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (x:Vec (K:=K) n)(L C:K)(h:ExactLip U f x L)(hC:0≤C)(hb:∀k,C<k→LocalLip U f x k):L≤C:=by
 by_cases hh:L≤C
 · exact hh
 · let k:K:=(L+C)/2
   have hk:0≤k:=by unfold k;grind
   have hkc:C<k:=by unfold k;grind
   have hl:=h.2.2 k hk (hb k hkc)
   unfold k at hl;grind
noncomputable def combineMap {n d:Nat}(δ:K)(u v:Vec (K:=K) n→Vec (K:=K) d):Vec (K:=K) n→Vec (K:=K) d:=
 fun x=>squash δ (midpoint (u x) (v x)) (halfdiff (u x) (v x))
theorem midpoint_half_bound {n d:Nat}(u v:Vec (K:=K) n→Vec (K:=K) d)(x y:Vec (K:=K) n)(c:K)
 (hu:distSq (u x) (u y)≤c*c*distSq x y)(hv:distSq (v x) (v y)≤c*c*distSq x y):
 distSq (midpoint (u x) (v x)) (midpoint (u y) (v y))+
 distSq (halfdiff (u x) (v x)) (halfdiff (u y) (v y))≤c*c*distSq x y:=by
 rw[midpoint_pair_dist];grind
theorem combine_global {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (C δ B:K)(hδ:0<δ)(hB:0≤B)(hs:4*δ*B≤1)
 (hu:GlobalLip U u C)(hv:GlobalLip U v C)(hM:∀x,U x→norm2 (midpoint (u x) (v x))≤B):
 GlobalLip U (combineMap δ u v) C:=by
 intro x y hx hy
 have h:=squash_bound_both δ B hδ hB hs (midpoint (u x) (v x)) (midpoint (u y) (v y)) (halfdiff (u x) (v x)) (halfdiff (u y) (v y)) (hM x hx) (hM y hy)
 have hh:=midpoint_half_bound u v x y C (hu x y hx hy) (hv x y hx hy)
 unfold combineMap
 grind
theorem halfdiff_global {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (C:K)(hu:GlobalLip U u C)(hv:GlobalLip U v C):
 GlobalLip U (fun x=>halfdiff (u x) (v x)) C:=by
 intro x y hx hy
 have h:=midpoint_half_bound u v x y C (hu x y hx hy) (hv x y hx hy)
 have hn:=distSq_nonneg (midpoint (u x) (v x)) (midpoint (u y) (v y))
 grind
theorem combine_local_bound {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (x:Vec (K:=K) n)(c δ B:K)(hδ:0<δ)(hB:0≤B)(hs:4*δ*B≤1)
 (hu:LocalLip U u x c)(hv:LocalLip U v x c)(hM:∀x,U x→norm2 (midpoint (u x) (v x))≤B):
 LocalLip U (combineMap δ u v) x c:=by
 obtain ⟨r,hr,hu'⟩:=hu
 obtain ⟨s,hs',hv'⟩:=hv
 obtain ⟨t,ht,htr,hts⟩:=minpos r s hr hs'
 have htr':t*t≤r*r:=square_mono _ _ (by grind) (by grind)
 have hts':t*t≤s*s:=square_mono _ _ (by grind) (by grind)
 refine ⟨t,ht,?_⟩
 intro y z hy hz hyt hzt
 have h1:=hu' y z hy hz (by grind) (by grind)
 have h2:=hv' y z hy hz (by grind) (by grind)
 have h:=squash_bound_both δ B hδ hB hs (midpoint (u y) (v y)) (midpoint (u z) (v z)) (halfdiff (u y) (v y)) (halfdiff (u z) (v z)) (hM y hy) (hM z hz)
 have hh:=midpoint_half_bound u v y z c h1 h2
 unfold combineMap
 grind
theorem combine_exact_upper {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (x:Vec (K:=K) n)(Lu Lv Lw C δ B:K)(hδ:0<δ)(hB:0≤B)(hs:4*δ*B≤1)
 (hu:ExactLip U u x Lu)(hv:ExactLip U v x Lv)(hw:ExactLip U (combineMap δ u v) x Lw)
 (hCu:Lu≤C)(hCv:Lv≤C)(hM:∀y,U y→norm2 (midpoint (u y) (v y))≤B):Lw≤C:=by
 apply exact_upper U _ x Lw C hw (by have:=hu.1;grind)
 intro c hc
 exact combine_local_bound U u v x c δ B hδ hB hs (hu.2.1 c (by grind)) (hv.2.1 c (by grind)) hM
theorem global_lip_near {n d:Nat}(U:Vec (K:=K) n→Prop)(f:Vec (K:=K) n→Vec (K:=K) d)
 (C:K)(hC:0≤C)(hG:GlobalLip U f C)(x:Vec (K:=K) n)(hx:U x)(r:K)(hr:0<r):
 ∃t:K,0<t∧∀y,U y→distSq y x<t*t→VNear (f x) (f y) r:=by
 let t:=r/(C+1)
 have ht:0<t:=positive_div _ _ hr (by grind)
 have htC:t*(C+1)=r:=by unfold t;grind
 refine ⟨t,ht,?_⟩
 intro y hy hdist i
 have hg:=hG y x hy hx
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left (a:=distSq y x) (b:=t*t) (by grind) (sq_nonneg C)
 have hh:=coord_sq_le (f y) (f x) i
 have hCt:0<C*t+t:=by have:=OrderedRing.mul_nonneg hC (by grind:0≤t);grind
 have hCt':0≤C*t:=OrderedRing.mul_nonneg hC (by grind:0≤t)
 have hprod:=OrderedRing.mul_pos ht (by grind:0<2*C*t+t)
 have heq:t*(2*C*t+t)=r*r-C*C*(t*t):=by
   calc
     _=(t*(C+1))*(t*(C+1))-C*C*(t*t):=by grind
     _=_:=by rw[htC]
 rw[heq] at hprod
 have hsq:(f y i-f x i)*(f y i-f x i)<r*r:=by grind
 exact abs_lt_from_square _ _ hr hsq
theorem combine_local_strict {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (x:Vec (K:=K) n)(hx:U x)(c δ B C:K)(_hc:0<c)(hδ:0<δ)(hB:0≤B)(hs:4*δ*B≤1)(hC:0≤C)
 (hu:LocalLip U u x c)(hv:LocalLip U v x c)(huG:GlobalLip U u C)(hvG:GlobalLip U v C)
 (hM:∀y,U y→norm2 (midpoint (u y) (v y))≤B)
 (hne:u x≠v x):
 ∃mu:K,0<mu∧mu=norm2 (halfdiff (u x) (v x))/2∧∃r:K,0<r∧∀y z,U y→U z→distSq y x<r*r→distSq z x<r*r→
 distSq (combineMap δ u v y) (combineMap δ u v z)≤c*c*distSq y z/(1+δ*mu):=by
 let dmap:=fun y=>halfdiff (u y) (v y)
 let D:=norm2 (dmap x)
 have hD:0<D:=halfdiff_nonzero _ _ hne
 let mu:=D/2
 have hmu:0<mu:=positive_div _ _ hD (by grind)
 let zero:Vec (K:=K) d:=fun _=>0
 obtain ⟨t,ht,ht'⟩:=distance_continuous (dmap x) zero mu hmu
 obtain ⟨s,hs',hsN⟩:=global_lip_near U dmap C hC (halfdiff_global U u v C huG hvG) x hx t ht
 have hdBound:∀y,U y→distSq y x<s*s→mu≤norm2 (dmap y):=by
   intro y hy hdist
   have hh:=ht' (dmap y) (hsN y hy hdist)
   have he1:distSq (dmap x) zero=D:=by unfold D zero distSq norm2 dot;congr 1;funext i;grind
   have he2:distSq (dmap y) zero=norm2 (dmap y):=by unfold zero distSq norm2 dot;congr 1;funext i;grind
   rw[he1,he2] at hh
   unfold Near at hh
   unfold mu at *
   grind
 obtain ⟨r1,hr1,hu'⟩:=hu
 obtain ⟨r2,hr2,hv'⟩:=hv
 obtain ⟨t1,ht1,h11,h12⟩:=minpos r1 r2 hr1 hr2
 obtain ⟨r,hr,h13,h14⟩:=minpos t1 s ht1 hs'
 have hr1':r*r≤r1*r1:=square_mono _ _ (by grind) (by grind)
 have hr2':r*r≤r2*r2:=square_mono _ _ (by grind) (by grind)
 have hrs':r*r≤s*s:=square_mono _ _ (by grind) (by grind)
 refine ⟨mu,hmu,rfl,r,hr,?_⟩
 intro y z hy hz hry hrz
 have h1:=hu' y z hy hz (by grind) (by grind)
 have h2:=hv' y z hy hz (by grind) (by grind)
 have hd1:=hdBound y hy (by grind)
 have hd2:=hdBound z hz (by grind)
 have hh:=squash_uniform_strict δ B mu hδ hB hs hmu (midpoint (u y) (v y)) (midpoint (u z) (v z)) (dmap y) (dmap z) (hM y hy) (hM z hz) hd1 hd2
 have hp:=midpoint_half_bound u v y z c h1 h2
 have hR:0<1+δ*mu:=by have:=OrderedRing.mul_pos hδ hmu;grind
 have hi:=positive_inv _ hR
 have hm:=OrderedRing.mul_le_mul_of_nonneg_right hp (by grind:0≤(1+δ*mu)⁻¹)
 unfold combineMap
 grind
#print axioms SmartNetworkRigid.combine_local_strict
theorem combine_strict_exact [CompleteOrder K] {n d:Nat}(U:Vec (K:=K) n→Prop)(u v:Vec (K:=K) n→Vec (K:=K) d)
 (x:Vec (K:=K) n)(hx:U x)(Lu Lv Lw δ B C:K)(hLu:0<Lu)(hLv:Lv≤Lu)
 (hδ:0<δ)(hB:0≤B)(hs:4*δ*B≤1)(hC:0≤C)
 (hu:ExactLip U u x Lu)(hv:ExactLip U v x Lv)(hw:ExactLip U (combineMap δ u v) x Lw)
 (huG:GlobalLip U u C)(hvG:GlobalLip U v C)(hM:∀y,U y→norm2 (midpoint (u y) (v y))≤B)
 (hne:u x≠v x):Lw<Lu:=by
 let mu:=norm2 (halfdiff (u x) (v x))/2
 have hmu:0<mu:=positive_div _ _ (halfdiff_nonzero _ _ hne) (by grind)
 let R:=1+δ*mu
 have hR:1<R:=by unfold R;have:=OrderedRing.mul_pos hδ hmu;grind
 obtain ⟨s,hsn,hss⟩:=complete_square_root R (by grind)
 have hs1:1<s:=by
   by_cases hh:1<s
   · exact hh
   · have hh':=square_mono s 1 hsn (by grind)
     grind
 let c:K:=(Lu+Lu*s)/2
 have hmul:=OrderedRing.mul_lt_mul_of_pos_left hs1 hLu
 have hc:Lu<c:=by unfold c;grind
 have hcs:c<Lu*s:=by unfold c;grind
 have hc0:0<c:=by grind
 obtain ⟨m,hm,heq,r,hr,hlocal⟩:=combine_local_strict U u v x hx c δ B C hc0 hδ hB hs hC
   (hu.2.1 c hc) (hv.2.1 c (by grind)) huG hvG hM hne
 change m=mu at heq
 rw[heq] at hlocal
 let k:=c/s
 have hk:0<k:=positive_div _ _ hc0 (by grind)
 have hks:k*s=c:=by unfold k;grind
 have hkl:k<Lu:=by
   by_cases hh:k<Lu
   · exact hh
   · have hm':=OrderedRing.mul_le_mul_of_nonneg_right (a:=Lu) (b:=k) (by grind) (by grind:0≤s)
     grind
 have hkL:LocalLip U (combineMap δ u v) x k:=by
   refine ⟨r,hr,?_⟩
   intro y z hy hz hry hrz
   have hh:=hlocal y z hy hz hry hrz
   change distSq (combineMap δ u v y) (combineMap δ u v z)≤c*c*distSq y z/R at hh
   have hEq:c*c*distSq y z/R=k*k*distSq y z:=by
     rw[←hss,←hks]
     have hn:s≠0:=by grind
     grind
   rw[hEq] at hh
   exact hh
 have hLw:=hw.2.2 k (by grind) hkL
 grind
theorem combine_agrees {n d:Nat}(u v:Vec (K:=K) n→Vec (K:=K) d)(δ:K)(x:Vec (K:=K) n)(h:u x=v x):
 combineMap δ u v x=u x:=by
 unfold combineMap squash midpoint halfdiff
 rw[h]
 have he:scaleV (1/2) (addV (v x) (v x))=v x:=by funext i;unfold scaleV addV;grind
 have hz:scaleV (1/2) (subV (v x) (v x))=(fun _=>0):=by funext i;unfold scaleV subV;grind
 rw[he,hz]
 have hzero:norm2 (fun _:Fin d=>(0:K))=0:=by unfold norm2;rw[dot_zeros]
 rw[hzero]
 funext i;unfold scaleV;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nn_sup_exists [CompleteOrder K](P:K→Prop)(hbound:∃B:K,0≤B∧∀z,P z→z≤B):∃s,NNSup P s:=by
 let Q:=fun z=>P z∨z=0
 obtain ⟨B,hB,h⟩:=hbound
 have hne:Q 0:=Or.inr rfl
 have hb:∀z,Q z→z≤B:=by
   intro z hz
   obtain hh|hh:=hz
   · exact h z hh
   · rw[hh];exact hB
 obtain ⟨s,hs,hmin⟩:=CompleteOrder.supremum Q ⟨0,hne⟩ ⟨B,hb⟩
 refine ⟨s,hs 0 hne,fun z hz=>hs z (Or.inl hz),?_⟩
 intro t ht h'
 exact hmin t (fun z hz=>hz.elim (h' z) (fun he=>by rw[he];exact ht))
def Tighter {n:Nat}(U:Vec (K:=K) n→Prop)(Lw Lu:Vec (K:=K) n→K):Prop:=
 ∃r q,NNSup (fun z=>∃x,U x∧Lu x<Lw x∧z=Lw x) r∧
 NNSup (fun z=>∃x,U x∧Lw x<Lu x∧z=Lu x) q∧r<q
theorem violation_gives_tighter [CompleteOrder K] {n d:Nat}(U bdry:Vec (K:=K) n→Prop)
 (u v:Vec (K:=K) n→Vec (K:=K) d)(Lu Lv:Vec (K:=K) n→K)(C B s:K)
 (hC:0≤C)(hB:0≤B)(hs:0<s)
 (huG:GlobalLip U u C)(hvG:GlobalLip U v C)
 (hu:∀x,U x→ExactLip U u x (Lu x))(hv:∀x,U x→ExactLip U v x (Lv x))
 (hM:∀x,U x→norm2 (midpoint (u x) (v x))≤B)
 (hbd:∀x,bdry x→u x=v x)
 (hmax:∀x,U x→Lv x≤Lu x∨Lv x≤s)
 (x:Vec (K:=K) n)(hx:U x)(hxs:s<Lu x)(hne:u x≠v x):
 ∃w:Vec (K:=K) n→Vec (K:=K) d,∃Lw:Vec (K:=K) n→K,
 GlobalLip U w C∧(∀y,bdry y→w y=u y)∧(∀y,U y→ExactLip U w y (Lw y))∧Tighter U Lw Lu:=by
 let δ:=1/(4*B+1)
 have hden:0<4*B+1:=by grind
 have hδ:0<δ:=positive_div _ _ (by grind) hden
 have heq:δ*(4*B+1)=1:=by unfold δ;grind
 have hsmall:4*δ*B≤1:=by grind
 let w:=combineMap δ u v
 have hwG:GlobalLip U w C:=combine_global U u v C δ B hδ hB hsmall huG hvG hM
 let Lw:=fun y=>Classical.choose (exact_lip_exists U w C hC hwG y)
 have hw:∀y,ExactLip U w y (Lw y):=fun y=>Classical.choose_spec (exact_lip_exists U w C hC hwG y)
 have hwbd:∀y,bdry y→w y=u y:=fun y hy=>combine_agrees u v δ y (hbd y hy)
 have hLmax:∀y,U y→Lw y≤Lu y∨Lw y≤s:=by
   intro y hy
   by_cases h:Lu y≤s
   · right
     have hLv:Lv y≤s:=by obtain hh|hh:=hmax y hy <;> grind
     exact combine_exact_upper U u v y _ _ _ s δ B hδ hB hsmall (hu y hy) (hv y hy) (hw y) h hLv hM
   · left
     have hLv:Lv y≤Lu y:=by obtain hh|hh:=hmax y hy <;> grind
     exact combine_exact_upper U u v y _ _ _ (Lu y) δ B hδ hB hsmall (hu y hy) (hv y hy) (hw y) (by grind) hLv hM
 have hLx:Lv x≤Lu x:=by obtain hh|hh:=hmax x hx <;> grind
 have hdrop:Lw x<Lu x:=combine_strict_exact U u v x hx _ _ _ δ B C (by grind) hLx hδ hB hsmall hC
   (hu x hx) (hv x hx) (hw x) huG hvG hM hne
 have hRise:∀z,(∃y,U y∧Lu y<Lw y∧z=Lw y)→z≤s:=by
   rintro z ⟨y,hy,hh,he⟩;obtain h'|h':=hLmax y hy <;> grind
 have hDrop:∀z,(∃y,U y∧Lw y<Lu y∧z=Lu y)→z≤C:=by
   rintro z ⟨y,hy,hh,he⟩
   have hloc:LocalLip U u y C:=⟨1,by grind,fun a b ha hb _ _=>huG a b ha hb⟩
   have hn:Lu y≤C:=(hu y hy).2.2 C hC hloc
   grind
 obtain ⟨r,hr⟩:=nn_sup_exists (fun z=>∃y,U y∧Lu y<Lw y∧z=Lw y) ⟨s,by grind,hRise⟩
 obtain ⟨q,hq⟩:=nn_sup_exists (fun z=>∃y,U y∧Lw y<Lu y∧z=Lu y) ⟨C,hC,hDrop⟩
 have hrs:r≤s:=hr.2.2 s (by grind) hRise
 have hqLu:Lu x≤q:=hq.2.1 _ ⟨x,hx,hdrop,rfl⟩
 exact ⟨w,Lw,hwG,hwbd,fun y _=>hw y,r,q,hr,hq,by grind⟩
#print axioms SmartNetworkRigid.violation_gives_tighter
end Field
end SmartNetworkRigid
