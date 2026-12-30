import SmartCILAssembly
import SmartSymmetricCommonTrace
namespace SmartCompactSequence
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartMatrixLimit SmartCILError SmartCovarianceRealization SmartOrthoComplement SmartCILAssembly SmartSymmetricCommonTrace
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def Increasing (f:Nat→Nat):Prop:=∀i j,i<j→f i<f j
def ScalarBW :Prop:=∀f:Nat→K, (∃M,0≤M∧∀i,Bound M (f i))→∃a:K,∃φ:Nat→Nat,Increasing φ∧Conv (fun i=>f (φ i)) a

theorem increasing_ge (f:Nat→Nat)(h:Increasing f):∀i,i≤f i:=by
 intro i
 induction i with
 |zero=>omega
 |succ i ih=>
   have h1:=h i (i+1) (by omega)
   omega

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem conv_subseq (f:Nat→K)(a:K)(h:Conv f a)(φ:Nat→Nat)(hφ:Increasing φ):Conv (fun i=>f (φ i)) a:=by
 intro eps he
 obtain ⟨N,hN⟩:=h eps he
 exact ⟨N,fun i hi=>hN (φ i) (Nat.le_trans hi (increasing_ge φ hφ i))⟩

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem vector_bw {n:Nat}(f:Fin n→Nat→K)(M:K)(hM:0≤M)
 (hf:∀i k,Bound M (f i k))(bw:ScalarBW (K:=K)):
 ∃a:V (K:=K) n,∃φ:Nat→Nat,Increasing φ∧∀i,Conv (fun k=>f i (φ k)) (a i):=by
 induction n with
 |zero=>exact ⟨fun i=>Fin.elim0 i,id,fun _ _ h=>h,fun i=>Fin.elim0 i⟩
 |succ n ih=>
   obtain ⟨a,φ,hφ,hA⟩:=ih (fun i=>f i.castSucc) (fun i k=>hf i.castSucc k)
   obtain ⟨b,ψ,hψ,hB⟩:=bw (fun k=>f (Fin.last n) (φ k)) ⟨M,hM,fun k=>hf (Fin.last n) (φ k)⟩
   refine ⟨Fin.lastCases b a,fun k=>φ (ψ k),fun i j hij=>hφ _ _ (hψ _ _ hij),?_⟩
   intro i
   refine Fin.lastCases (motive:=fun i=>Conv (fun k=>f i (φ (ψ k))) (Fin.lastCases b a i)) ?_ ?_ i
   · simpa only[Fin.lastCases_last] using hB
   · intro i
     rw[Fin.lastCases_castSucc]
     exact conv_subseq _ _ (hA i) ψ hψ

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rectangular_bw {m n:Nat}(f:Fin m→Fin n→Nat→K)(M:K)(hM:0≤M)
 (hf:∀i j k,Bound M (f i j k))(bw:ScalarBW (K:=K)):
 ∃a:Fin m→V (K:=K) n,∃φ:Nat→Nat,Increasing φ∧∀i j,Conv (fun k=>f i j (φ k)) (a i j):=by
 induction m with
 |zero=>exact ⟨fun i=>Fin.elim0 i,id,fun _ _ h=>h,fun i=>Fin.elim0 i⟩
 |succ m ih=>
   obtain ⟨a,φ,hφ,hA⟩:=ih (fun i=>f i.castSucc) (fun i j k=>hf i.castSucc j k)
   obtain ⟨b,ψ,hψ,hB⟩:=vector_bw (fun j k=>f (Fin.last m) j (φ k)) M hM (fun j k=>hf (Fin.last m) j (φ k)) bw
   refine ⟨Fin.lastCases b a,fun k=>φ (ψ k),fun i j hij=>hφ _ _ (hψ _ _ hij),?_⟩
   intro i
   refine Fin.lastCases (motive:=fun i=>∀j,Conv (fun k=>f i j (φ (ψ k))) (Fin.lastCases b a i j)) ?_ ?_ i
   · intro j;simpa only[Fin.lastCases_last] using hB j
   · intro i j
     rw[Fin.lastCases_castSucc]
     exact conv_subseq _ _ (hA i j) ψ hψ

theorem elliptic_subseq {n:Nat}(As:Nat→Matrix (K:=K) n)(lam Lam:K)(hl:0<lam)(hL:lam≤Lam)
 (hA:∀k,Elliptic lam Lam (As k))(bw:ScalarBW (K:=K)):
 ∃A:Matrix (K:=K) n,∃φ:Nat→Nat,Increasing φ∧Elliptic lam Lam A∧
 (∀i j,Conv (fun k=>As (φ k) i j) (A i j)):=by
 obtain ⟨A,φ,hφ,hConv⟩:=rectangular_bw (fun i j k=>As k i j) Lam (by grind)
   (fun i j k=>elliptic_entries lam Lam hl hL (As k) (hA k) i j) bw
 exact ⟨A,φ,hφ,conv_matrix_elliptic (fun k=>As (φ k)) A lam Lam hConv (fun k=>hA (φ k)),hConv⟩

local instance:NatCast K:=Semiring.natCast

theorem actual_exponents_from_bounded_CIL {l:Nat}
 (x y:V (K:=K) (l+2))(hW:0<gramW x y)(roots:RootExists (K:=K))(bw:ScalarBW (K:=K))
 (As:Nat→Matrix (K:=K) (l+2))(lam Lam alpha beta:K)(hl:0<lam)(hL:lam≤Lam)
 (hEll:∀k,Elliptic lam Lam (As k))
 (eps:Nat→K)(hEps:Conv eps 0)(hEps0:∀k,0≤eps k)
 (hCIL:∀(e:Fin l→V (K:=K) (l+2)),Orthonormal e→
    (∀i,dot (e i) x=0∧dot (e i) y=0)→
    (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))→
    ∀k,∃X Y:Matrix (K:=K) (l+2),
      (∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps k*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) u v)∧
      tracePair X (As k)≤alpha*bilin (As k) (dualP x y) (dualP x y)∧
      tracePair Y (As k)≤beta*bilin (As k) (dualQ x y) (dualQ x y)):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 obtain ⟨A,φ,hφ,hA,hConv⟩:=elliptic_subseq As lam Lam hl hL hEll bw
 apply actual_exponents_from_CIL_sequence x y hW roots (fun k=>As (φ k)) A hConv lam Lam alpha beta hl hL
   (fun k=>hEll (φ k)) (fun k=>eps (φ k)) (conv_subseq eps 0 hEps φ hφ) (fun k=>hEps0 (φ k))
 intro e hE hOrtho hSpan k
 exact hCIL e hE hOrtho hSpan (φ k)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem outer_trace {n:Nat}(A:Matrix (K:=K) n)(p:V (K:=K) n):
 tracePair (outer p p) A=bilin A p p:=by
 unfold tracePair outer
 rw[bilin_expansion]
 congr 1;funext i;congr 1;funext j;grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem outer_symm {n:Nat}(p:V (K:=K) n):Symmetric (outer p p):=by
 intro i j;unfold outer;grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem shifted_trace {n:Nat}(A X:Matrix (K:=K) n)(p:V (K:=K) n)(alpha:K):
 tracePair (matSub X (matScale alpha (outer p p))) A=tracePair X A-alpha*bilin A p p:=by
 have he:matSub X (matScale alpha (outer p p))=matAdd X (matScale (-alpha) (outer p p)):=by
   funext i j;unfold matSub matAdd matScale;grind
 rw[he,trace_add,trace_scale_left,outer_trace]
 grind

-- Operator-level source interface on symmetric CIL jets.
theorem actual_exponents_from_operator_jets {l:Nat}
 (x y:V (K:=K) (l+2))(hW:0<gramW x y)(roots:RootExists (K:=K))(bw:ScalarBW (K:=K))
 (F:Matrix (K:=K) (l+2)→K)(lam Lam alpha beta:K)(hl:0<lam)(hL:lam≤Lam)
 (hCompact:CompactTraceMin (K:=K) (l+2))
 (hHom:∀Y:Matrix (K:=K) (l+2),Symmetric Y→∀k:K,0≤k→F (matScale k Y)=k*F Y)
 (hH1:∀M N,Symmetric M→PSD N→lam*tr N≤F (matSub M N)-F M∧F (matSub M N)-F M≤Lam*tr N)
 (hSpectral:∀N:Matrix (K:=K) (l+2),Symmetric N→∃P Q A,PSD P∧PSD Q∧N=matSub P Q∧Elliptic lam Lam A∧
    tracePair N A=lam*tr P-Lam*tr Q)
 (eps:Nat→K)(hEps:Conv eps 0)(hEps0:∀k,0≤eps k)
 (hJet:∀k,∃X Y:Matrix (K:=K) (l+2),Symmetric X∧Symmetric Y∧
    F (matScale (-1) (matSub X (matScale alpha (outer (dualP x y) (dualP x y)))))≤0∧
    0≤F (matSub Y (matScale beta (outer (dualQ x y) (dualQ x y))))∧
    ∀(e:Fin l→V (K:=K) (l+2)),Orthonormal e→
    (∀i,dot (e i) x=0∧dot (e i) y=0)→
    (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))→
      ∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps k*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) u v):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 let p:=dualP x y
 let q:=dualQ x y
 have hEx:∀k,∃A:Matrix (K:=K) (l+2),Elliptic lam Lam A∧
    ∀(e:Fin l→V (K:=K) (l+2)),Orthonormal e→
    (∀i,dot (e i) x=0∧dot (e i) y=0)→
    (∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))→
    ∃X Y:Matrix (K:=K) (l+2),
      (∀u v,Hess x y u v≤bilin X u u+bilin Y v v+
         eps k*blockError (wedgeD x y e) (wedgeE x y e) (wedgeF x y e) (wedgeG x y e) u v)∧
      tracePair X A≤alpha*bilin A p p∧
      tracePair Y A≤beta*bilin A q q:=by
   intro k
   obtain ⟨X,Y,hXS,hYS,hFX,hFY,hBlock⟩:=hJet k
   let X':=matSub X (matScale alpha (outer p p))
   let Y':=matSub Y (matScale beta (outer q q))
   have hXS':Symmetric X':=matSub_sym X _ hXS (matScale_sym _ alpha (outer_symm p))
   have hYS':Symmetric Y':=matSub_sym Y _ hYS (matScale_sym _ beta (outer_symm q))
   obtain ⟨A,hA,hX,hY⟩:=symmetric_common_matrix_from_compact F X' Y' hXS' hYS' lam Lam hl hL hCompact hFX hFY
      (hHom Y' hYS') hH1 hSpectral
   unfold X' at hX
   unfold Y' at hY
   rw[shifted_trace] at hX hY
   refine ⟨A,hA,?_⟩
   intro e hE hOrtho hSpan
   exact ⟨X,Y,hBlock e hE hOrtho hSpan,by grind,by grind⟩
 let As:Nat→Matrix (K:=K) (l+2):=fun k=>Classical.choose (hEx k)
 have he:∀k,Elliptic lam Lam (As k):=fun k=>(Classical.choose_spec (hEx k)).1
 apply actual_exponents_from_bounded_CIL x y hW roots bw As lam Lam alpha beta hl hL he eps hEps hEps0
 intro e hE hOrtho hSpan k
 exact (Classical.choose_spec (hEx k)).2 e hE hOrtho hSpan

end SmartCompactSequence
#print axioms SmartCompactSequence.increasing_ge
#print axioms SmartCompactSequence.conv_subseq
#print axioms SmartCompactSequence.vector_bw
#print axioms SmartCompactSequence.rectangular_bw
#print axioms SmartCompactSequence.elliptic_subseq

#print axioms SmartCompactSequence.actual_exponents_from_bounded_CIL
#print axioms SmartCompactSequence.outer_trace
#print axioms SmartCompactSequence.outer_symm
#print axioms SmartCompactSequence.shifted_trace

#print axioms SmartCompactSequence.actual_exponents_from_operator_jets
