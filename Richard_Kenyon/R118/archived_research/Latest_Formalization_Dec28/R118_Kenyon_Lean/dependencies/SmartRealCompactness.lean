import SmartSpectralSelector
namespace SmartRealCompactness
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartMatrixLimit SmartCILError SmartCovarianceRealization SmartOrthoComplement SmartCILAssembly SmartCompactSequence SmartSpectralSelector
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def SupExists :Prop:=∀S:K→Prop,(∃x,S x)→(∃M,∀x,S x→x≤M)→
 ∃a,(∀x,S x→x≤a)∧∀eps,0<eps→∃x,S x∧a-eps≤x
def PositiveNullSequence :Prop:=∃eps:Nat→K,(∀k,0<eps k)∧Conv eps 0

theorem inf_exists (sup:SupExists (K:=K))(S:K→Prop)(hne:∃x,S x)(hBound:∃M,∀x,S x→M≤x):
 ∃a,(∀x,S x→a≤x)∧∀eps,0<eps→∃x,S x∧x≤a+eps:=by
 obtain ⟨x,hx⟩:=hne
 obtain ⟨M,hM⟩:=hBound
 obtain ⟨a,ha,hApprox⟩:=sup (fun x=>S (-x)) ⟨-x,by
   have he: - -x=x:=by grind
   rwa[he]⟩
   ⟨-M,by intro x hx;have h:=hM (-x) hx;grind⟩
 refine ⟨-a,?_,?_⟩
 · intro y hy
   have h:=ha (-y) (by
     have he: - -y=y:=by grind
     rwa[he])
   grind
 · intro eps he
   obtain ⟨y,hy,hNear⟩:=hApprox eps he
   exact ⟨-y,hy,by grind⟩

theorem conv_posPart (f:Nat→K)(a:K)(h:Conv f a):Conv (fun k=>posPart (f k)) (posPart a):=by
 intro eps he
 obtain ⟨N,hN⟩:=h eps he
 refine ⟨N,?_⟩
 intro k hk
 have h1:=hN k hk
 change Bound eps (posPart (f k)-posPart a)
 unfold Bound at *
 unfold posPart
 split <;> split <;> grind

theorem conv_trace {n:Nat}(X:Matrix (K:=K) n)(As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)
 (h:∀i j,Conv (fun k=>As k i j) (A i j)):Conv (fun k=>tracePair X (As k)) (tracePair X A):=by
 unfold tracePair
 exact conv_sum _ _ (fun i=>conv_sum _ _ (fun j=>conv_mul _ _ _ _ (conv_const _) (h i j)))

theorem conv_distNegative (f g:Nat→K)(a b:K)(hf:Conv f a)(hg:Conv g b):
 Conv (fun k=>distNegative (f k) (g k)) (distNegative a b):=by
 unfold distNegative
 exact conv_add _ _ _ _ (conv_mul _ _ _ _ (conv_posPart f a hf) (conv_posPart f a hf))
    (conv_mul _ _ _ _ (conv_posPart g b hg) (conv_posPart g b hg))

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem conv_uniform_vector {n:Nat}(f:Fin n→Nat→K)(a:V (K:=K) n)
 (h:∀i,Conv (f i) (a i))(eps:K)(he:0<eps):
 ∃N:Nat,∀k,N≤k→∀i,Bound eps (f i k-a i):=by
 induction n with
 |zero=>exact ⟨0,fun _ _ i=>Fin.elim0 i⟩
 |succ n ih=>
   obtain ⟨N,hN⟩:=ih (fun i=>f i.castSucc) (fun i=>a i.castSucc) (fun i=>h i.castSucc)
   obtain ⟨M,hM⟩:=h (Fin.last n) eps he
   refine ⟨max N M,?_⟩
   intro k hk i
   refine Fin.lastCases (motive:=fun i=>Bound eps (f i k-a i)) ?_ ?_ i
   · exact hM k (by omega)
   · intro i;exact hN k (by omega) i

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem conv_uniform_matrix {m n:Nat}(f:Fin m→Fin n→Nat→K)(a:Fin m→V (K:=K) n)
 (h:∀i j,Conv (f i j) (a i j))(eps:K)(he:0<eps):
 ∃N:Nat,∀k,N≤k→∀i j,Bound eps (f i j k-a i j):=by
 induction m with
 |zero=>exact ⟨0,fun _ _ i=>Fin.elim0 i⟩
 |succ m ih=>
   obtain ⟨N,hN⟩:=ih (fun i=>f i.castSucc) (fun i=>a i.castSucc) (fun i=>h i.castSucc)
   obtain ⟨M,hM⟩:=conv_uniform_vector (f (Fin.last m)) (a (Fin.last m)) (h (Fin.last m)) eps he
   refine ⟨max N M,?_⟩
   intro k hk i
   refine Fin.lastCases (motive:=fun i=>∀j,Bound eps (f i j k-a i j)) ?_ ?_ i
   · exact hM k (by omega)
   · intro i;exact hN k (by omega) i

theorem mat_seq_closed {n:Nat}(E:Matrix (K:=K) n→Prop)(hE:MatClosed E)
 (As:Nat→Matrix (K:=K) n)(A:Matrix (K:=K) n)(hAs:∀k,E (As k))
 (hConv:∀i j,Conv (fun k=>As k i j) (A i j)):E A:=by
 apply hE
 intro eps he
 obtain ⟨N,hN⟩:=conv_uniform_matrix (fun i j k=>As k i j) A hConv eps he
 refine ⟨As N,hAs N,?_⟩
 intro i j
 have h:=hN N (by omega) i j
 unfold Bound at *
 grind

theorem compact_trace_min_from_scalar {n:Nat}(sup:SupExists (K:=K))(bw:ScalarBW (K:=K))
 (null:PositiveNullSequence (K:=K)):CompactTraceMin (K:=K) n:=by
 intro E X Y hne hB hClosed
 obtain ⟨A0,h0⟩:=hne
 obtain ⟨B,hB0,hBound⟩:=hB
 let f:Matrix (K:=K) n→K:=fun A=>distNegative (tracePair X A) (tracePair Y A)
 let S:K→Prop:=fun x=>∃A,E A∧f A=x
 have hS:∃x,S x:=⟨f A0,A0,h0,rfl⟩
 have hLower:∃M,∀x,S x→M≤x:=by
   refine ⟨0,?_⟩
   intro x hx
   obtain ⟨A,hA,hx⟩:=hx
   rw[←hx]
   unfold f distNegative
   have h1:=square_nonnegative (posPart (tracePair X A))
   have h2:=square_nonnegative (posPart (tracePair Y A))
   grind
 obtain ⟨a,hLower,hApprox⟩:=inf_exists sup S hS hLower
 obtain ⟨eps,hEps,hNull⟩:=null
 have hEx:∀k,∃A,E A∧f A≤a+eps k:=by
   intro k
   obtain ⟨v,hv,hNear⟩:=hApprox (eps k) (hEps k)
   obtain ⟨A,hA,hv⟩:=hv
   exact ⟨A,hA,by rwa[hv]⟩
 let As:Nat→Matrix (K:=K) n:=fun k=>Classical.choose (hEx k)
 have hAs:∀k,E (As k):=fun k=>(Classical.choose_spec (hEx k)).1
 have hNear:∀k,f (As k)≤a+eps k:=fun k=>(Classical.choose_spec (hEx k)).2
 obtain ⟨A,φ,hφ,hConv⟩:=rectangular_bw (fun i j k=>As k i j) B hB0 (fun i j k=>hBound _ (hAs k) i j) bw
 have hA:=mat_seq_closed E hClosed (fun k=>As (φ k)) A (fun k=>hAs (φ k)) hConv
 have hFC:Conv (fun k=>f (As (φ k))) (f A):=conv_distNegative _ _ _ _
     (conv_trace X _ A hConv) (conv_trace Y _ A hConv)
 have hEpsC:=conv_subseq eps 0 hNull φ hφ
 have hlim:=conv_le _ _ _ _ hFC (conv_add _ _ _ _ (conv_const a) hEpsC) (fun k=>hNear (φ k))
 have hAmin:f A≤a:=by exact Std.le_trans hlim (by grind)
 refine ⟨A,hA,?_⟩
 intro C hC
 exact Std.le_trans hAmin (hLower (f C) ⟨C,hC,rfl⟩)

theorem conv_quadratic {n:Nat}(N:Matrix (K:=K) n)(v:Nat→V (K:=K) n)(a:V (K:=K) n)
 (h:∀i,Conv (fun k=>v k i) (a i)):Conv (fun k=>bilin N (v k) (v k)) (bilin N a a):=by
 have he:(fun k=>bilin N (v k) (v k))=(fun k=>sumV (fun i=>sumV (fun j=>v k i*N i j*v k j))):=by funext k;rw[bilin_expansion]
 rw[he,bilin_expansion]
 exact conv_sum _ _ (fun i=>conv_sum _ _ (fun j=>conv_mul _ _ _ _ (conv_mul _ _ _ _ (h i) (conv_const _)) (h j)))

theorem conv_vector_norm {n:Nat}(v:Nat→V (K:=K) n)(a:V (K:=K) n)
 (h:∀i,Conv (fun k=>v k i) (a i)):Conv (fun k=>dot (v k) (v k)) (dot a a):=by
 unfold dot
 exact conv_sum _ _ (fun i=>conv_mul _ _ _ _ (h i) (h i))

theorem unit_bound {n:Nat}(v:V (K:=K) n)(h:dot v v=1)(i:Fin n):Bound 1 (v i):=by
 have hs:=sum_ge_each (fun j=>v j*v j) (fun j=>square_nonnegative _) i
 change v i*v i≤dot v v at hs
 rw[h] at hs
 unfold Bound
 constructor
 · by_cases hh:-1≤v i
   · exact hh
   · exfalso
     have h1:=OrderedRing.mul_pos (show 0< -v i-1 by grind) (show 0< -v i+1 by grind)
     grind
 · by_cases hh:v i≤1
   · exact hh
   · exfalso
     have h1:=OrderedRing.mul_pos (show 0<v i-1 by grind) (show 0<v i+1 by grind)
     grind

theorem rayleigh_bounded {n:Nat}(N:Matrix (K:=K) n):
 ∃M:K,∀v:V (K:=K) n,dot v v=1→bilin N v v≤M:=by
 obtain ⟨B,hB,hBound⟩:=matrix_entry_bound N
 refine ⟨sumV (fun _:Fin n=>sumV (fun _:Fin n=>B)),?_⟩
 intro v hv
 rw[bilin_expansion]
 apply sum_le
 intro i
 apply sum_le
 intro j
 have h1:=product_bound (1:K) B (v i) (N i j) (by grind) hB (unit_bound v hv i) (hBound i j)
 have h2:=product_bound (1*B) (1:K) (v i*N i j) (v j) (by grind) (by grind) h1 (unit_bound v hv j)
 unfold Bound at h2
 grind

theorem rayleigh_max_from_scalar (sup:SupExists (K:=K))(bw:ScalarBW (K:=K))
 (null:PositiveNullSequence (K:=K)):RayleighMax (K:=K):=by
 intro n N hN
 let S:K→Prop:=fun a=>∃v:V (K:=K) (n+1),dot v v=1∧bilin N v v=a
 let v0:V (K:=K) (n+1):=basis (Fin.last n)
 have hv0:dot v0 v0=1:=by unfold v0;rw[basis_orthogonal,if_pos rfl]
 have hne:∃a,S a:=⟨bilin N v0 v0,v0,hv0,rfl⟩
 obtain ⟨M,hM⟩:=rayleigh_bounded N
 have hBound:∃M,∀a,S a→a≤M:=by
   refine ⟨M,?_⟩
   intro a ha
   obtain ⟨v,hv,hv2⟩:=ha
   rw[←hv2];exact hM v hv
 obtain ⟨a,hA,hNear⟩:=sup S hne hBound
 obtain ⟨eps,hEps,hNull⟩:=null
 have hEx:∀k,∃v:V (K:=K) (n+1),dot v v=1∧a-eps k≤bilin N v v:=by
   intro k
   obtain ⟨s,hs,hNear⟩:=hNear (eps k) (hEps k)
   obtain ⟨v,hv,hs⟩:=hs
   exact ⟨v,hv,by rwa[hs]⟩
 let vs:Nat→V (K:=K) (n+1):=fun k=>Classical.choose (hEx k)
 have hVs:∀k,dot (vs k) (vs k)=1:=fun k=>(Classical.choose_spec (hEx k)).1
 have hClose:∀k,a-eps k≤bilin N (vs k) (vs k):=fun k=>(Classical.choose_spec (hEx k)).2
 obtain ⟨v,φ,hφ,hConv⟩:=vector_bw (fun i k=>vs k i) 1 (by grind) (fun i k=>unit_bound (vs k) (hVs k) i) bw
 have hNorm:=conv_vector_norm (fun k=>vs (φ k)) v hConv
 have h1:=conv_le _ _ _ _ hNorm (conv_const 1) (fun k=>by rw[hVs];exact Std.le_refl _)
 have h2:=conv_le _ _ _ _ (conv_const 1) hNorm (fun k=>by rw[hVs];exact Std.le_refl _)
 have hv:dot v v=1:=by grind
 have hF:=conv_quadratic N (fun k=>vs (φ k)) v hConv
 have hEpsC:=conv_subseq eps 0 hNull φ hφ
 have hF2:=conv_sub _ _ _ _ (conv_const a) hEpsC
 have h3:=conv_le _ _ _ _ hF2 hF (fun k=>hClose (φ k))
 refine ⟨v,hv,?_⟩
 intro w hw
 have h4:=hA (bilin N w w) ⟨w,hw,rfl⟩
 grind

def MonotoneSeq (f:Nat→K):Prop:=∀i j,i≤j→f i≤f j
def AntitoneSeq (f:Nat→K):Prop:=∀i j,i≤j→f j≤f i

theorem monotone_converges (sup:SupExists (K:=K))(f:Nat→K)(hMon:MonotoneSeq f)
 (hb:∃M,∀i,f i≤M):∃a,Conv f a:=by
 let S:K→Prop:=fun x=>∃i,f i=x
 obtain ⟨M,hM⟩:=hb
 have hne:∃x,S x:=⟨f 0,0,rfl⟩
 have hB:∃M,∀x,S x→x≤M:=⟨M,by intro x hx;obtain ⟨i,hi⟩:=hx;rw[←hi];exact hM i⟩
 obtain ⟨a,ha,hNear⟩:=sup S hne hB
 refine ⟨a,?_⟩
 intro eps he
 obtain ⟨v,hv,hClose⟩:=hNear eps he
 obtain ⟨N,hN⟩:=hv
 refine ⟨N,?_⟩
 intro i hi
 have h1:=hMon N i hi
 have h2:=ha (f i) ⟨i,rfl⟩
 unfold Bound
 grind

theorem antitone_converges (sup:SupExists (K:=K))(f:Nat→K)(hMon:AntitoneSeq f)
 (hb:∃M,∀i,M≤f i):∃a,Conv f a:=by
 obtain ⟨M,hM⟩:=hb
 have hMon':MonotoneSeq (fun i=> -f i):=by intro i j hij;have h:=hMon i j hij;grind
 obtain ⟨a,ha⟩:=monotone_converges sup _ hMon' ⟨-M,fun i=>by have h:=hM i;grind⟩
 have h:=conv_neg _ _ ha
 have he:(fun i=> -(-f i))=f:=by funext i;grind
 rw[he] at h
 exact ⟨-a,h⟩

theorem steps_increasing (φ:Nat→Nat)(h:∀i,φ i<φ (i+1)):Increasing φ:=by
 intro i j hij
 induction j with
 |zero=>omega
 |succ j ih=>
   have h1:=h j
   by_cases hh:i=j
   · subst i;exact h1
   · have hij':i<j:=by omega
     have h2:=ih hij'
     omega

omit [Field K] [LT K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem steps_monotone (f:Nat→K)(h:∀i,f i≤f (i+1)):MonotoneSeq f:=by
 intro i j hij
 induction j with
 |zero=>
   have hh:i=0:=by omega
   subst i
   exact Std.le_refl _
 |succ j ih=>
   by_cases hh:i=j+1
   · subst i;exact Std.le_refl _
   · exact Std.le_trans (ih (by omega)) (h j)

theorem monotone_subsequence (f:Nat→K):
 ∃φ:Nat→Nat,Increasing φ∧(MonotoneSeq (fun k=>f (φ k))∨AntitoneSeq (fun k=>f (φ k))):=by
 classical
 let peak:Nat→Prop:=fun i=>∀j,i<j→f j≤f i
 by_cases hPeaks:∀N:Nat,∃i:Nat,N≤i∧peak i
 · let next:Nat→Nat:=fun i=>Classical.choose (hPeaks (i+1))
   have hNext:∀i,i<next i∧peak (next i):=by
     intro i
     unfold next
     have h:=Classical.choose_spec (hPeaks (i+1))
     exact ⟨by omega,h.2⟩
   let φ:Nat→Nat:=fun k=>Nat.rec (Classical.choose (hPeaks 0)) (fun _ i=>next i) k
   have hStep:∀i,φ i<φ (i+1):=fun i=>(hNext (φ i)).1
   have hp:∀i,peak (φ i):=by
     intro i;cases i with
     |zero=>exact (Classical.choose_spec (hPeaks 0)).2
     |succ i=>exact (hNext (φ i)).2
   have hInc:=steps_increasing φ hStep
   refine ⟨φ,hInc,Or.inr ?_⟩
   intro i j hij
   by_cases he:i=j
   · subst j;exact Std.le_refl _
   · exact hp i (φ j) (hInc i j (by omega))
 · have hNo:∃N:Nat,∀i,N≤i→¬peak i:=by
     by_cases hh:∃N:Nat,∀i,N≤i→¬peak i
     · exact hh
     · exfalso
       apply hPeaks
       intro N
       by_cases h:∃i:Nat,N≤i∧peak i
       · exact h
       · exfalso
         apply hh
         exact ⟨N,fun i hi hpi=>h ⟨i,hi,hpi⟩⟩
   obtain ⟨N,hN⟩:=hNo
   have hNext:∀i,N≤i→∃j,i<j∧f i<f j:=by
     intro i hi
     by_cases hh:∃j,i<j∧f i<f j
     · exact hh
     · exfalso
       apply hN i hi
       intro j hj
       by_cases h:f j≤f i
       · exact h
       · exfalso;exact hh ⟨j,hj,by grind⟩
   let next:Nat→Nat:=fun i=>if hi:N≤i then Classical.choose (hNext i hi) else N
   have hstep:∀i,N≤i→i<next i∧f i<f (next i):=by
     intro i hi;unfold next;rw[dif_pos hi];exact Classical.choose_spec (hNext i hi)
   let φ:Nat→Nat:=fun k=>Nat.rec N (fun _ i=>next i) k
   have hInv:∀i,N≤φ i:=by
     intro i;induction i with
     |zero=>exact Nat.le_refl _
     |succ i ih=>have h:φ i<φ (i+1):=(hstep (φ i) ih).1;omega
   have hInc:Increasing φ:=steps_increasing φ (fun i=>(hstep (φ i) (hInv i)).1)
   have hMono:MonotoneSeq (fun k=>f (φ k)):=steps_monotone _ (fun i=>Std.le_of_lt (hstep (φ i) (hInv i)).2)
   exact ⟨φ,hInc,Or.inl hMono⟩

theorem scalar_bw_from_sup (sup:SupExists (K:=K)):ScalarBW (K:=K):=by
 intro f hb
 obtain ⟨M,hM,hBound⟩:=hb
 obtain ⟨φ,hφ,hMon⟩:=monotone_subsequence f
 cases hMon with
 |inl h=>
   obtain ⟨a,ha⟩:=monotone_converges sup _ h ⟨M,fun i=>(hBound (φ i)).2⟩
   exact ⟨a,φ,hφ,ha⟩
 |inr h=>
   obtain ⟨a,ha⟩:=antitone_converges sup _ h ⟨-M,fun i=>(hBound (φ i)).1⟩
   exact ⟨a,φ,hφ,ha⟩

local instance:NatCast K:=Semiring.natCast

theorem nat_nonnegative (n:Nat):0≤(n:K):=by
 induction n with
 |zero=>rw[Semiring.natCast_zero];exact Std.le_refl _
 |succ n ih=>rw[Semiring.natCast_succ];grind

theorem nat_le {m n:Nat}(h:m≤n):(m:K)≤(n:K):=by
 have he:m+(n-m)=n:=by omega
 have hc:=congrArg (fun i:Nat=>(i:K)) he
 rw[Semiring.natCast_add] at hc
 have hd:=nat_nonnegative (K:=K) (n-m)
 grind

theorem arch_from_sup (sup:SupExists (K:=K))(a:K):∃n:Nat,a<(n:K):=by
 by_cases h:∃n:Nat,a<(n:K)
 · exact h
 · exfalso
   let S:K→Prop:=fun x=>∃n:Nat,(n:K)=x
   have hne:∃x,S x:=⟨(0:Nat),0,rfl⟩
   have hB:∃M,∀x,S x→x≤M:=by
     refine ⟨a,?_⟩
     intro x hx
     obtain ⟨n,hn⟩:=hx
     rw[←hn]
     by_cases hh:(n:K)≤a
     · exact hh
     · exfalso;exact h ⟨n,by grind⟩
   obtain ⟨b,hb,hNear⟩:=sup S hne hB
   have he:0<(2:K)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
   obtain ⟨x,hx,hxNear⟩:=hNear (2:K)⁻¹ he
   obtain ⟨n,hn⟩:=hx
   have h1:=hb ((n+1:Nat):K) ⟨n+1,rfl⟩
   rw[Semiring.natCast_succ,hn] at h1
   have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind

theorem positive_null_from_sup (sup:SupExists (K:=K)):PositiveNullSequence (K:=K):=by
 let f:Nat→K:=fun n=>((n+1:Nat):K)⁻¹
 have hPos:∀n,0<((n+1:Nat):K):=by intro n;rw[Semiring.natCast_succ];have h:=nat_nonnegative (K:=K) n;grind
 have hf:∀n,0<f n:=fun n=>Field.IsOrdered.inv_pos_iff.mpr (hPos n)
 refine ⟨f,hf,?_⟩
 intro eps he
 obtain ⟨N,hN⟩:=arch_from_sup sup eps⁻¹
 refine ⟨N,?_⟩
 intro k hk
 have h1:=nat_le (K:=K) (show N≤k+1 by omega)
 have h2:eps⁻¹<((k+1:Nat):K):=by grind
 have h3:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt h2) (Std.le_of_lt (hf k))
 have hcan:((k+1:Nat):K)*f k=1:=Field.mul_inv_cancel (by have h:=hPos k;grind)
 rw[hcan] at h3
 have h4:=OrderedRing.mul_le_mul_of_nonneg_left h3 (Std.le_of_lt he)
 have hEps:eps*eps⁻¹=1:=Field.mul_inv_cancel (by grind)
 have heq:eps*(eps⁻¹*f k)=f k:=by calc
   _=(eps*eps⁻¹)*f k:=by grind
   _=_:=by rw[hEps];grind
 rw[heq] at h4
 unfold Bound
 have hnn:=hf k
 grind

theorem roots_from_sup (sup:SupExists (K:=K)):RootExists (K:=K):=by
 intro a ha
 let S:K→Prop:=fun x=>0≤x∧x*x≤a
 have hne:∃x,S x:=⟨0,by unfold S;grind⟩
 have hBound:∃M,∀x,S x→x≤M:=by
   refine ⟨a+1,?_⟩
   intro x hx
   unfold S at hx
   by_cases hh:x≤a+1
   · exact hh
   · exfalso
     have hx1:1<x:=by grind
     have hg:=OrderedRing.mul_lt_mul_of_pos_left hx1 (show 0<x by grind)
     grind
 obtain ⟨r,hUpper,hApprox⟩:=sup S hne hBound
 have hr:0≤r:=hUpper 0 (by unfold S;grind)
 have hle:r*r≤a:=by
   by_cases hh:r*r≤a
   · exact hh
   · exfalso
     let gap:=r*r-a
     have hg:0<gap:=by unfold gap;grind
     let δ:=gap*(1+2*r)⁻¹
     have hInv:0<(1+2*r)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
     have hd:0<δ:=OrderedRing.mul_pos hg hInv
     have hc:(1+2*r)*(1+2*r)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have he:(1+2*r)*δ=gap:=by unfold δ;grind
     obtain ⟨x,hx,hClose⟩:=hApprox δ hd
     have hxr:=hUpper x hx
     unfold S at hx
     have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show r-x≤δ by grind) (show 0≤r+x by grind)
     have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show r+x≤2*r by grind) (show 0≤δ by grind)
     have h3: (r-x)*(r+x)≤δ*(2*r):=Std.le_trans h1 h2
     unfold gap at he
     grind
 have hge:a≤r*r:=by
   by_cases hh:a≤r*r
   · exact hh
   · exfalso
     let gap:=a-r*r
     have hg:0<gap:=by unfold gap;grind
     let δ:=gap*(2+2*r+gap)⁻¹
     have hInv:0<(2+2*r+gap)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
     have hd:0<δ:=OrderedRing.mul_pos hg hInv
     have hc:(2+2*r+gap)*(2+2*r+gap)⁻¹=1:=Field.mul_inv_cancel (by grind)
     have he:(2+2*r+gap)*δ=gap:=by unfold δ;grind
     have hδ1:δ≤1:=by
       have h:=OrderedRing.mul_le_mul_of_nonneg_right (show gap≤2+2*r+gap by grind) (Std.le_of_lt hInv)
       unfold δ
       rw[hc] at h
       exact h
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left hδ1 (Std.le_of_lt hd)
     have h2:=OrderedRing.mul_nonneg (show 0≤gap by grind) (Std.le_of_lt hd)
     have hrδ:(r+δ)*(r+δ)≤a:=by unfold gap at he h2;grind
     have h3:=hUpper (r+δ) (by unfold S;exact ⟨by grind,hrδ⟩)
     grind
 exact ⟨r,hr,by grind⟩

-- Only real ordered-field completeness and actual PDE jet interface remain.
theorem actual_exponents_from_complete_field_jets {l:Nat}
 (x y:V (K:=K) (l+2))(hW:0<gramW x y)(sup:SupExists (K:=K))
 (F:Matrix (K:=K) (l+2)→K)(lam Lam alpha beta:K)(hl:0<lam)(hL:lam≤Lam)
 (hHom:∀Y:Matrix (K:=K) (l+2),Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hJet:∀eps:K,0<eps→∃X Y:Matrix (K:=K) (l+2),Symmetric X∧Symmetric Y∧
    F (matScale (-1) (matSub X (matScale alpha (outer (dualP x y) (dualP x y)))))≤0∧
    0≤F (matSub Y (matScale beta (outer (dualQ x y) (dualQ x y))))∧
    ∀(e:Fin l→V (K:=K) (l+2)),Orthonormal e→
    (∀i,dot (e i) x=0∧dot (e i) y=0)→
    (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))→
      ∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) u v):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 let roots:=roots_from_sup sup
 let bw:=scalar_bw_from_sup sup
 let null:=positive_null_from_sup sup
 let compact:CompactTraceMin (K:=K) (l+2):=compact_trace_min_from_scalar sup bw null
 let ray:=rayleigh_max_from_scalar sup bw null
 obtain ⟨eps,hPos,hConv⟩:=null
 exact actual_exponents_from_operator_jets x y hW roots bw F lam Lam alpha beta hl hL compact hHom hH1
   (fun N hN=>symmetric_spectral_selector N hN roots ray lam Lam hL)
   eps hConv (fun k=>Std.le_of_lt (hPos k)) (fun k=>hJet (eps k) (hPos k))

end SmartRealCompactness
#print axioms SmartRealCompactness.inf_exists
#print axioms SmartRealCompactness.conv_posPart
#print axioms SmartRealCompactness.conv_trace
#print axioms SmartRealCompactness.conv_distNegative
#print axioms SmartRealCompactness.conv_uniform_vector
#print axioms SmartRealCompactness.conv_uniform_matrix
#print axioms SmartRealCompactness.mat_seq_closed
#print axioms SmartRealCompactness.compact_trace_min_from_scalar

#print axioms SmartRealCompactness.conv_quadratic
#print axioms SmartRealCompactness.conv_vector_norm
#print axioms SmartRealCompactness.unit_bound
#print axioms SmartRealCompactness.rayleigh_bounded
#print axioms SmartRealCompactness.rayleigh_max_from_scalar

#print axioms SmartRealCompactness.monotone_converges
#print axioms SmartRealCompactness.antitone_converges
#print axioms SmartRealCompactness.steps_increasing
#print axioms SmartRealCompactness.steps_monotone
#print axioms SmartRealCompactness.monotone_subsequence
#print axioms SmartRealCompactness.scalar_bw_from_sup

#print axioms SmartRealCompactness.nat_nonnegative
#print axioms SmartRealCompactness.nat_le
#print axioms SmartRealCompactness.arch_from_sup
#print axioms SmartRealCompactness.positive_null_from_sup

#print axioms SmartRealCompactness.roots_from_sup

#print axioms SmartRealCompactness.actual_exponents_from_complete_field_jets
