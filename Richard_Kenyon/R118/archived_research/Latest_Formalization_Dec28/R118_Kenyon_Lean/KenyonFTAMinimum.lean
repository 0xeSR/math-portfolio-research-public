import KenyonFTADirection
namespace KenyonFTAMinimum
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartMatrixLimit SmartCompactSequence SmartRealCompactness KenyonRealRootStability KenyonPolynomialBridge KenyonComplexCompact KenyonComplexRoots KenyonFTADirection
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {K F:Type} [Field K] [Field F] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K:=Semiring.natCast
local instance : NatCast F:=Semiring.natCast
theorem normSq_conv (c:Coords K F)(xs:Nat→F)(z:F)(h:CConv c xs z):
 Conv (fun k=>normSq c (xs k)) (normSq c z):=by
 unfold normSq
 exact conv_add _ _ _ _ (conv_mul _ _ _ _ h.1 h.1) (conv_mul _ _ _ _ h.2 h.2)
theorem normSq_bound_coords (c:Coords K F)(M:K)(hM:0≤M)(x:F)(hx:normSq c x≤M):
 CBound c (M+1) x:=by
 have hB:0≤M+1:=by grind
 have hlarge:M<(M+1)*(M+1):=by have h:=sq_nonnegative M;grind
 constructor
 · by_cases h:Bound (M+1) (c.re x)
   · exact h
   · exfalso
     have hh:=sq_outside _ _ hB h
     have hI:=sq_nonnegative (c.im x)
     unfold normSq at hx
     grind
 · by_cases h:Bound (M+1) (c.im x)
   · exact h
   · exfalso
     have hh:=sq_outside _ _ hB h
     have hR:=sq_nonnegative (c.re x)
     unfold normSq at hx
     grind
theorem complex_subsequence (sup:SupExists (K:=K))(c:Coords K F)(xs:Nat→F)(B:K)(hB:0≤B)
 (h:∀k,CBound c B (xs k)):
 ∃z:F,∃φ:Nat→Nat,(∀k,k≤φ k)∧CConv c (fun k=>xs (φ k)) z:=by
 have bw:=scalar_bw_from_sup sup
 obtain ⟨a,α,hα,ha⟩:=bw (fun k=>c.re (xs k)) ⟨B,hB,fun k=>(h k).1⟩
 obtain ⟨b,β,hβ,hb⟩:=bw (fun k=>c.im (xs (α k))) ⟨B,hB,fun k=>(h (α k)).2⟩
 let z:=c.ofParts a b
 let φ:=fun k=>α (β k)
 have hφ:∀k,k≤φ k:=by
   intro k
   have h1:=increasing_ge α hα (β k)
   have h2:=increasing_ge β hβ k
   unfold φ
   omega
 refine ⟨z,φ,hφ,?_,?_⟩
 · rw[c.re_mk]
   exact conv_subseq _ _ ha β hβ
 · rw[c.im_mk]
   exact hb
theorem pow_zero_pos (n:Nat)(hn:0<n):(0:F)^n=0:=by
 cases n with
 |zero=>omega
 |succ n=>rw[Semiring.pow_succ];grind
theorem polynomial_bounded_sublevel (sup:SupExists (K:=K))(c:Coords K F)(n:Nat)(hn:0<n)
 (p:V (K:=F) (n+1))(hLead:p (Fin.last n)≠0)(M:K)(hM:0≤M):
 ∃B:K,0≤B∧∀x:F,normSq c (evalP n p x)≤M→CBound c B x:=by
 by_cases h:∃B:K,0≤B∧∀x:F,normSq c (evalP n p x)≤M→CBound c B x
 · exact h
 · exfalso
   have hBad:∀k:Nat,∃x:F,normSq c (evalP n p x)≤M∧¬CBound c ((k+1:Nat):K) x:=by
     intro k
     by_cases he:∃x:F,normSq c (evalP n p x)≤M∧¬CBound c ((k+1:Nat):K) x
     · exact he
     · exfalso
       apply h
       refine ⟨(k+1:Nat),nat_nonnegative _,?_⟩
       intro x hx
       by_cases hb:CBound c ((k+1:Nat):K) x
       · exact hb
       · exact False.elim (he ⟨x,hx,hb⟩)
   let xs:Nat→F:=fun k=>Classical.choose (hBad k)
   have hx:∀k,normSq c (evalP n p (xs k))≤M∧¬CBound c ((k+1:Nat):K) (xs k):=fun k=>Classical.choose_spec (hBad k)
   have hxne:∀k,xs k≠0:=by
     intro k he
     have hh:=(hx k).2
     rw[he] at hh
     apply hh
     unfold CBound Bound
     rw[c.zero_re,c.zero_im]
     have hn:=nat_nonnegative (K:=K) (k+1)
     grind
   have hInv:=c_inverse_diverging sup c xs (fun k=>(hx k).2)
   obtain ⟨y,φ,hφ,hY⟩:=complex_subsequence sup c (fun k=>evalP n p (xs k)) (M+1) (by grind)
     (fun k=>normSq_bound_coords c M hM _ (hx k).1)
   have hInvφ:CConv c (fun k=>(xs (φ k))⁻¹) 0:=cconv_reindex c _ _ hInv φ hφ
   have hPow:=cconv_pow c _ _ hInvφ n
   rw[pow_zero_pos n hn] at hPow
   have hProd:=cconv_mul c _ _ _ _ hY hPow
   have hZero:y*0=0:=by grind
   rw[hZero] at hProd
   have hRev:CConv c (fun k=>revP n p (xs (φ k))⁻¹) (revP n p 0):=
     cconv_rev c n (fun _=>p) p _ 0 (fun i=>cconv_const c (p i)) hInvφ
   have hEq:(fun k=>revP n p (xs (φ k))⁻¹)=(fun k=>evalP n p (xs (φ k))*(xs (φ k))⁻¹^n):=by
     funext k
     rw[←reverse_identity n p _ (hxne (φ k))]
   rw[hEq] at hRev
   have hLeadZero:=cconv_unique c _ _ _ hRev hProd
   rw[reverse_at_zero] at hLeadZero
   exact hLead hLeadZero
theorem polynomial_minimum (sup:SupExists (K:=K))(c:Coords K F)(n:Nat)(hn:0<n)
 (p:V (K:=F) (n+1))(hLead:p (Fin.last n)≠0):
 ∃z:F,∀x:F,normSq c (evalP n p z)≤normSq c (evalP n p x):=by
 let S:K→Prop:=fun a=>∃x:F,normSq c (evalP n p x)=a
 obtain ⟨a,ha,hNear⟩:=inf_exists sup S ⟨normSq c (evalP n p 0),0,rfl⟩
    ⟨0,by intro y hy;obtain ⟨x,rfl⟩:=hy;exact normSq_nonneg c _⟩
 have ha0:0≤a:=by
   by_cases h:0≤a
   · exact h
   · exfalso
     obtain ⟨b,hb,hb'⟩:=hNear (-a/2) (by grind)
     obtain ⟨x,hx⟩:=hb
     have hN:=normSq_nonneg c (evalP n p x)
     grind
 obtain ⟨eps,heps,hE⟩:=positive_null_from_sup sup
 obtain ⟨N,hN⟩:=hE 1 (by grind)
 have hApprox:∀k:Nat,∃x:F,normSq c (evalP n p x)≤a+eps (k+N):=by
   intro k
   obtain ⟨b,⟨x,hx⟩,hb⟩:=hNear (eps (k+N)) (heps (k+N))
   exact ⟨x,by rw[hx];exact hb⟩
 let xs:Nat→F:=fun k=>Classical.choose (hApprox k)
 have hx:∀k,normSq c (evalP n p (xs k))≤a+eps (k+N):=fun k=>Classical.choose_spec (hApprox k)
 have hlower:∀k,a≤normSq c (evalP n p (xs k)):=fun k=>ha _ ⟨xs k,rfl⟩
 have hBound:∀k,normSq c (evalP n p (xs k))≤a+1:=by
   intro k
   have h:=hN (k+N) (by omega)
   unfold Bound at h
   have hh:=hx k
   grind
 obtain ⟨B,hB,hB'⟩:=polynomial_bounded_sublevel sup c n hn p hLead (a+1) (by grind)
 obtain ⟨z,φ,hφ,hz⟩:=complex_subsequence sup c xs B hB (fun k=>hB' _ (hBound k))
 have hEval:CConv c (fun k=>evalP n p (xs (φ k))) (evalP n p z):=cconv_eval c n (fun _=>p) p _ _ (fun i=>cconv_const c (p i)) hz
 have hValue:=normSq_conv c _ _ hEval
 have hLimit:Conv (fun k=>normSq c (evalP n p (xs (φ k)))) a:=by
   intro e he
   obtain ⟨J,hJ⟩:=hE e he
   refine ⟨J,?_⟩
   intro k hk
   have hh:=hφ k
   have h1:=hJ (φ k+N) (by omega)
   have h2:=hx (φ k)
   have h3:=hlower (φ k)
   unfold Bound at h1 ⊢
   grind
 have hEq:=conv_unique _ _ _ hValue hLimit
 refine ⟨z,fun x=>?_⟩
 rw[hEq]
 exact ha _ ⟨x,rfl⟩
end KenyonFTAMinimum
#print axioms KenyonFTAMinimum.polynomial_bounded_sublevel
#print axioms KenyonFTAMinimum.polynomial_minimum

