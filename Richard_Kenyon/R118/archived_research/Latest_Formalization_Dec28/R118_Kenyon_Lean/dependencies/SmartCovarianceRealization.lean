import SmartCILError
namespace SmartCovarianceRealization
open Lean.Grind SmartFinsler SmartFinslerCone SmartSupConvolution SmartCoercivity SmartSubgradient SmartWedgeHessian SmartCovarianceBlock SmartWedgeTrace SmartCommonTrace SmartTraceCompensation SmartMatrixLimit SmartCILError
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
def RootExists :Prop:=∀a:K,0≤a→∃r:K,0≤r∧r*r=a

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prefix_quad {n:Nat}(A:Matrix (K:=K) (n+1))(u:V (K:=K) n):
 bilin (fun i j=>A i.castSucc j.castSucc) u u=bilin A (Fin.lastCases 0 u) (Fin.lastCases 0 u):=by
 rw[bilin_expansion,bilin_expansion]
 rw[sumV]
 simp only[Fin.lastCases_last,Fin.lastCases_castSucc]
 have h:(fun i:Fin n=>sumV (fun j:Fin (n+1)=>u i*A i.castSucc j*Fin.lastCases 0 u j))=
    (fun i:Fin n=>sumV (fun j:Fin n=>u i*A i.castSucc j.castSucc*u j)):=by
   funext i
   rw[sumV]
   simp only[Fin.lastCases_castSucc,Fin.lastCases_last]
   grind
 rw[h]
 have h0:(fun j:Fin (n+1)=>(0:K)*A (Fin.last n) j*Fin.lastCases 0 u j)=(fun _=>0):=by funext j;grind
 rw[h0,sum_zero]
 grind

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prefix_psd {n:Nat}(A:Matrix (K:=K) (n+1))(hA:PSD A):
 PSD (fun i j:Fin n=>A i.castSucc j.castSucc):=by
 exact ⟨fun i j=>hA.1 _ _,fun u=>by rw[prefix_quad];exact hA.2 _⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem basis_col {n:Nat}(A:Matrix (K:=K) n)(u:V (K:=K) n)(j:Fin n):
 bilin A u (basis j)=dot (fun i=>A i j) u:=by
 unfold bilin mv dot
 have h:(fun i:Fin n=>u i*dot (A i) (basis j))=(fun i=>A i j*u i):=by
   funext i;rw[dot_basis];grind
 -- unfold dot before applying dot_basis may expand it; change back.
 change sumV (fun i=>u i*dot (A i) (basis j))=_
 rw[h]

theorem pivot_decomp {n:Nat}(A:Matrix (K:=K) n)(hA:PSD A)(j:Fin n)
 (roots:RootExists (K:=K)):
 ∃z:V (K:=K) n,∃B:Matrix (K:=K) n,PSD B∧(∀i,B i j=0)∧(∀i k,A i k=B i k+z i*z k):=by
 have ha:0≤A j j:=by
   have h:=hA.2 (basis j)
   rwa[bilin_basis_pair] at h
 by_cases hz:A j j=0
 · have hrow:∀i,A i j=0:=by
     intro i
     have h:=psd_cauchy_general A hA (basis i) (basis j)
     rw[bilin_basis_pair,bilin_basis_pair,bilin_basis_pair,hz] at h
     have hsq:=square_nonnegative (A i j)
     have h0:A i j*A i j=0:=by grind
     grind
   exact ⟨fun _=>0,A,hA,hrow,fun i k=>by grind⟩
 · obtain ⟨r,hr,hr2⟩:=roots (A j j) ha
   have hp:0<r:=by grind
   have hcan:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
   let z:V (K:=K) n:=fun i=>A i j*r⁻¹
   let B:Matrix (K:=K) n:=fun i k=>A i k-z i*z k
   refine ⟨z,B,?_,?_,?_⟩
   · constructor
     · intro i k;unfold B;rw[hA.1 i k];grind
     · intro u
       have he:B=matAdd A (matScale (-1) (outer z z)):=by funext i k;unfold B matAdd matScale outer;grind
       rw[he,matrix_add_form]
       change 0≤bilin A u u+bilin (fun i k=> -1*outer z z i k) u u
       rw[bilin_mat_scale,outer_form]
       have hzform:dot z u=bilin A u (basis j)*r⁻¹:=by
         unfold dot z
         have h:(fun i:Fin n=>A i j*r⁻¹*u i)=(fun i=>r⁻¹*(A i j*u i)):=by funext i;grind
         rw[h,sum_scale,basis_col];unfold dot;grind
       rw[hzform]
       have h:=psd_cauchy_general A hA u (basis j)
       rw[bilin_basis_pair,←hr2] at h
       have hscale:=OrderedRing.mul_le_mul_of_nonneg_right h (square_nonnegative r⁻¹)
       have h1:(bilin A u u*(r*r))*(r⁻¹*r⁻¹)=bilin A u u:=by calc
         _=bilin A u u*(r*r⁻¹)*(r*r⁻¹):=by grind
         _=_:=by rw[hcan];grind
       rw[h1] at hscale
       grind
   · intro i
     unfold B z
     rw[←hr2]
     grind
   · intro i k;unfold B;grind

theorem psd_factor {n:Nat}(A:Matrix (K:=K) n)(hA:PSD A)(roots:RootExists (K:=K)):
 ∃L:Fin n→V (K:=K) n,∀i j,sumV (fun k=>L k i*L k j)=A i j:=by
 induction n with
 |zero=>
   exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
 |succ n ih=>
   obtain ⟨z,B,hB,hzero,hdecomp⟩:=pivot_decomp A hA (Fin.last n) roots
   obtain ⟨L,hL⟩:=ih (fun i j=>B i.castSucc j.castSucc) (prefix_psd B hB)
   let M:Fin (n+1)→V (K:=K) (n+1):=Fin.lastCases z (fun k=>Fin.lastCases 0 (L k))
   refine ⟨M,?_⟩
   intro i j
   rw[sumV]
   unfold M
   simp only[Fin.lastCases_last,Fin.lastCases_castSucc]
   rw[hdecomp i j]
   refine Fin.lastCases (motive:=fun i=>sumV (fun k:Fin n=>Fin.lastCases 0 (L k) i*Fin.lastCases 0 (L k) j)+z i*z j=B i j+z i*z j) ?_ ?_ i
   · simp only[Fin.lastCases_last]
     have h:(fun k:Fin n=>(0:K)*Fin.lastCases 0 (L k) j)=(fun _=>0):=by funext k;grind
     rw[h,sum_zero,hB.1 _ _,hzero]
   · intro i
     simp only[Fin.lastCases_castSucc]
     refine Fin.lastCases (motive:=fun j=>sumV (fun k:Fin n=>L k i*Fin.lastCases 0 (L k) j)+z i.castSucc*z j=B i.castSucc j+z i.castSucc*z j) ?_ ?_ j
     · simp only[Fin.lastCases_last]
       have h:(fun k:Fin n=>L k i*0)=(fun _=>0):=by funext k;grind
       rw[h,sum_zero,hzero]
     · intro j
       simp only[Fin.lastCases_castSucc]
       rw[hL i j]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_split (m n:Nat)(f:Fin (m+n)→K):
 sumV f=sumV (fun i=>f (Fin.castAdd n i))+sumV (fun j=>f (Fin.natAdd m j)):=by
 induction n with
 |zero=>
   have he:(fun i:Fin m=>f (Fin.castAdd 0 i))=f :=by funext i;congr 1
   rw[he]
   change _=_+0;grind
 |succ n ih=>
   rw[sumV,ih,sumV]
   have h1:(fun i:Fin m=>f (Fin.castAdd n i).castSucc)=(fun i=>f (Fin.castAdd (n+1) i)) :=by funext i;congr 1
   have h2:(fun j:Fin n=>f (Fin.natAdd m j).castSucc)=(fun j=>f (Fin.natAdd m j.castSucc)):=by funext j;rw[Fin.castSucc_natAdd]
   rw[h1,h2,Fin.natAdd_last]
   grind

def blockMatrix {n:Nat}(A B C:Matrix (K:=K) n):Matrix (K:=K) (n+n):=
 fun i=>Fin.addCases (fun k j=>Fin.addCases (A k) (C k) j)
   (fun k j=>Fin.addCases (fun l=>C l k) (B k) j) i
omit [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem block_symm {n:Nat}(A B C:Matrix (K:=K) n)(hA:Symmetric A)(hB:Symmetric B):
 Symmetric (blockMatrix A B C):=by
 intro i j
 refine Fin.addCases (motive:=fun i=>blockMatrix A B C i j=blockMatrix A B C j i) ?_ ?_ i
 · intro i
   refine Fin.addCases (motive:=fun j=>blockMatrix A B C (Fin.castAdd n i) j=blockMatrix A B C j (Fin.castAdd n i)) ?_ ?_ j
   · intro j;simp only[blockMatrix,Fin.addCases_left,hA i j]
   · intro j;simp only[blockMatrix,Fin.addCases_left,Fin.addCases_right]
 · intro i
   refine Fin.addCases (motive:=fun j=>blockMatrix A B C (Fin.natAdd n i) j=blockMatrix A B C j (Fin.natAdd n i)) ?_ ?_ j
   · intro j;simp only[blockMatrix,Fin.addCases_left,Fin.addCases_right]
   · intro j;simp only[blockMatrix,Fin.addCases_right,hB i j]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem block_quad {n:Nat}(A B C:Matrix (K:=K) n)(z:V (K:=K) (n+n)):
 let u:V (K:=K) n:=fun i=>z (Fin.castAdd n i)
 let v:V (K:=K) n:=fun i=>z (Fin.natAdd n i)
 bilin (blockMatrix A B C) z z=bilin A u u+2*bilin C u v+bilin B v v:=by
 dsimp only
 rw[bilin_expansion,bilin_expansion,bilin_expansion,bilin_expansion,sum_split n n]
 have hL:(fun i:Fin n=>sumV (fun j:Fin (n+n)=>z (Fin.castAdd n i)*blockMatrix A B C (Fin.castAdd n i) j*z j))=
    (fun i=>sumV (fun j:Fin n=>z (Fin.castAdd n i)*A i j*z (Fin.castAdd n j))+
       sumV (fun j:Fin n=>z (Fin.castAdd n i)*C i j*z (Fin.natAdd n j))) :=by
   funext i
   rw[sum_split n n]
   simp only[blockMatrix,Fin.addCases_left,Fin.addCases_right]
 have hR:(fun i:Fin n=>sumV (fun j:Fin (n+n)=>z (Fin.natAdd n i)*blockMatrix A B C (Fin.natAdd n i) j*z j))=
    (fun i=>sumV (fun j:Fin n=>z (Fin.natAdd n i)*C j i*z (Fin.castAdd n j))+
       sumV (fun j:Fin n=>z (Fin.natAdd n i)*B i j*z (Fin.natAdd n j))) :=by
   funext i
   rw[sum_split n n]
   simp only[blockMatrix,Fin.addCases_left,Fin.addCases_right]
 rw[hL,hR,sum_add,sum_add]
 have h:(sumV (fun i:Fin n=>sumV (fun j:Fin n=>z (Fin.natAdd n i)*C j i*z (Fin.castAdd n j))))=
    sumV (fun i:Fin n=>sumV (fun j:Fin n=>z (Fin.castAdd n i)*C i j*z (Fin.natAdd n j))) :=by
   rw[sum_comm]
   congr 1;funext i;congr 1;funext j;grind
 rw[h]
 grind

theorem rank_one_realization {n:Nat}(A:Matrix (K:=K) n)(hA:PSD A)
 (p q:V (K:=K) n)(t r s:K)(hr:0<r)(hs:0<s)
 (hR:r*r=bilin A p p)(hS:s*s=bilin A q q)(roots:RootExists (K:=K)):
 ∃m:Nat,∃w:V (K:=K) m,∃U Vv:Fin m→V (K:=K) n,
 (∀k,0≤w k)∧
 (∀i j,mean w (fun k=>U k i*U k j)=A i j)∧
 (∀i j,mean w (fun k=>Vv k i*Vv k j)=t*t*A i j)∧
 (∀i j,mean w (fun k=>U k i*Vv k j)=crossMatrix A p q t r s i j):=by
 let B:Matrix (K:=K) n:=fun i j=>t*t*A i j
 let C:=crossMatrix A p q t r s
 have hB:Symmetric B:=by intro i j;unfold B;rw[hA.1 i j]
 have hp:PSD (blockMatrix A B C):=by
   constructor
   · exact block_symm A B C hA.1 hB
   · intro z
     rw[block_quad]
     unfold B
     rw[bilin_mat_scale]
     exact rank_one_covariance_block_psd A hA p q _ _ t r s hr hs hR hS
 obtain ⟨L,hL⟩:=psd_factor _ hp roots
 refine ⟨n+n,fun _=>1,fun k i=>L k (Fin.castAdd n i),fun k i=>L k (Fin.natAdd n i),fun _=>by grind,?_,?_,?_⟩
 · intro i j
   unfold mean
   have he:(fun k:Fin (n+n)=>(1:K)*(L k (Fin.castAdd n i)*L k (Fin.castAdd n j)))=
        (fun k=>L k (Fin.castAdd n i)*L k (Fin.castAdd n j)):=by funext k;grind
   rw[he,hL]
   simp only[blockMatrix,Fin.addCases_left]
 · intro i j
   unfold mean
   have he:(fun k:Fin (n+n)=>(1:K)*(L k (Fin.natAdd n i)*L k (Fin.natAdd n j)))=
        (fun k=>L k (Fin.natAdd n i)*L k (Fin.natAdd n j)):=by funext k;grind
   rw[he,hL]
   simp only[blockMatrix,Fin.addCases_right,B]
 · intro i j
   unfold mean
   have he:(fun k:Fin (n+n)=>(1:K)*(L k (Fin.castAdd n i)*L k (Fin.natAdd n j)))=
        (fun k=>L k (Fin.castAdd n i)*L k (Fin.natAdd n j)):=by funext k;grind
   rw[he,hL]
   simp only[blockMatrix,Fin.addCases_left,Fin.addCases_right,C]

theorem positive_dual_norm {n:Nat}(x y:V (K:=K) n)(hW:0<gramW x y):
 0<dot (dualP x y) (dualP x y)∧0<dot (dualQ x y) (dualQ x y):=by
 have hb:=dual_basis_exact x y hW
 constructor
 · by_cases h:0<dot (dualP x y) (dualP x y)
   · exact h
   · exfalso
     have hp:=dot_self_zero (dualP x y) (by grind)
     have h1:=hb.1
     rw[hp,zero_dot_left] at h1
     grind
 · by_cases h:0<dot (dualQ x y) (dualQ x y)
   · exact h
   · exfalso
     have hq:=dot_self_zero (dualQ x y) (by grind)
     have h1:=hb.2.2.2
     rw[hq,zero_dot_left] at h1
     grind

local instance:NatCast K:=Semiring.natCast
theorem actual_exponents_from_limit {n l:Nat}(x y:V (K:=K) n)(hW:0<gramW x y)
 (e:Fin l→V (K:=K) n)(hE:Orthonormal e)
 (hOrtho:∀i,dot (e i) x=0∧dot (e i) y=0)
 (hSpan:∀u,perpPart x y u=synthesis e (fun i=>dot (e i) u))
 (A:Matrix (K:=K) n)(lam Lam alpha beta r s:K)
 (hl:0<lam)(hL:lam≤Lam)(hA:Elliptic lam Lam A)
 (hr:0<r)(hs:0<s)
 (hr2:r*r=bilin A (dualP x y) (dualP x y))(hs2:s*s=bilin A (dualQ x y) (dualQ x y))
 (roots:RootExists (K:=K))
 (hLimit:∀t,0<t→contraction x y e A (fun i j=>t*t*A i j) (crossMatrix A (dualP x y) (dualQ x y) t r s)
     ≤alpha*(r*r)+t*t*beta*(s*s)):
 0<1+alpha-(l:K)*lam/Lam∧0<1+beta-(l:K)*lam/Lam∧
 1≤(1+alpha-(l:K)*lam/Lam)*(1+beta-(l:K)*lam/Lam):=by
 let p:=dualP x y
 let q:=dualQ x y
 have ⟨hp,hq⟩:=positive_dual_norm x y hW
 obtain ⟨pR,hpR,hp2⟩:=roots (dot p p) (by exact Std.le_of_lt hp)
 obtain ⟨qR,hqR,hq2⟩:=roots (dot q q) (by exact Std.le_of_lt hq)
 have hpR':0<pR:=by grind
 have hqR':0<qR:=by grind
 obtain ⟨w1,hw1,hw12⟩:=roots (sumV (fun i=>bilin A (e i) p*bilin A (e i) p)) (sum_nonnegative _ (fun i=>square_nonnegative _))
 obtain ⟨w2,hw2,hw22⟩:=roots (sumV (fun i=>bilin A (e i) q*bilin A (e i) q)) (sum_nonnegative _ (fun i=>square_nonnegative _))
 apply actual_dual_exponent_bound x y hW e hE hOrtho hSpan A lam Lam alpha beta r s pR qR w1 w2 hl hL hA hr hs hpR' hqR' hw1 hw2 hr2 hs2 hp2 hq2 hw12 hw22
 intro t ht
 have hPSD:=elliptic_psd lam Lam (by exact Std.le_of_lt hl) A hA
 obtain ⟨m,w,U,Vv,hw,hU,hV,hUV⟩:=rank_one_realization A hPSD p q t r s hr hs hr2 hs2 roots
 refine ⟨m,w,U,Vv,hU,hV,hUV,?_⟩
 rw[covariance_contraction x y hW e hE hSpan A (fun i j=>t*t*A i j) (crossMatrix A p q t r s) w U Vv hU hV hUV]
 exact hLimit t ht

end SmartCovarianceRealization
#print axioms SmartCovarianceRealization.prefix_quad
#print axioms SmartCovarianceRealization.prefix_psd
#print axioms SmartCovarianceRealization.basis_col
#print axioms SmartCovarianceRealization.pivot_decomp
#print axioms SmartCovarianceRealization.psd_factor

#print axioms SmartCovarianceRealization.sum_split
#print axioms SmartCovarianceRealization.block_symm
#print axioms SmartCovarianceRealization.block_quad
#print axioms SmartCovarianceRealization.rank_one_realization

#print axioms SmartCovarianceRealization.positive_dual_norm
#print axioms SmartCovarianceRealization.actual_exponents_from_limit
