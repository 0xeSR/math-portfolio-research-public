import R141CapSupport
namespace R141Determinant
open Lean.Grind R141Polar R141Packing R141CapSupport
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
abbrev Matrix (n:Nat):=Fin n→Fin n→K
-- Symmetric absolute bound, avoids requiring an imported real norm.
def bounded (b x:K):Prop:= -b≤x∧x≤b
theorem bounded_nonneg (b x:K)(hx:bounded b x):0≤b:=by unfold bounded at hx;grind
theorem bounded_add (a b x y:K)(hx:bounded a x)(hy:bounded b y):bounded (a+b) (x+y):=by
 unfold bounded at *;grind
theorem bounded_neg (a x:K)(hx:bounded a x):bounded a (-x):=by unfold bounded at *;grind
theorem bounded_mul (a b x y:K)(hx:bounded a x)(hy:bounded b y):bounded (a*b) (x*y):=by
 have ha:=bounded_nonneg a x hx
 have hb:=bounded_nonneg b y hy
 unfold bounded at *
 by_cases hx0:0≤x <;> by_cases hy0:0≤y
 · have hl:=OrderedRing.mul_nonneg hx0 hy0
   have hu1:=OrderedRing.mul_le_mul_of_nonneg_right hx.2 hy0
   have hu2:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 ha
   have hpos:=OrderedRing.mul_nonneg ha hb
   grind
 · have hn:0≤ -y:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right hx.2 hn
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show -y≤b by grind) ha
   have h3:=OrderedRing.mul_nonneg hx0 hn
   have hpos:=OrderedRing.mul_nonneg ha hb
   grind
 · have hn:0≤ -x:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show -x≤a by grind) hy0
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left hy.2 ha
   have h3:=OrderedRing.mul_nonneg hn hy0
   have hpos:=OrderedRing.mul_nonneg ha hb
   grind
 · have hnx:0≤ -x:=by grind
   have hny:0≤ -y:=by grind
   have h1:=OrderedRing.mul_le_mul_of_nonneg_right (show -x≤a by grind) hny
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left (show -y≤b by grind) ha
   have h3:=OrderedRing.mul_nonneg hnx hny
   have hpos:=OrderedRing.mul_nonneg ha hb
   grind
theorem bounded_sum {n:Nat}(f:V (K:=K) n)(B:K)(h:∀i,bounded B (f i)):
 bounded ((n:K)*B) (sumV f):=by
 induction n with
 | zero=>unfold bounded; simp only[sumV];grind
 | succ n ih=>
   simp only[sumV]
   have h1:=ih (fun i=>f i.castSucc) (fun i=>h i.castSucc)
   have hh:=bounded_add _ _ _ _ h1 (h (Fin.last n))
   have he:((n:K)*B+B)=(((n+1:Nat):K)*B):=by grind
   rwa[he] at hh
-- Delete column j, retaining its original order; row 0 always deleted.
def skip {n:Nat}(j:Fin (n+1))(i:Fin n):Fin (n+1):=
 if h:i.val<j.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩
def minor {n:Nat}(M:Matrix (K:=K) (n+1))(j:Fin (n+1)):Matrix (K:=K) n:=
 fun i k=>M i.succ (skip j k)
def sign (j:Nat):K:=if j%2=0 then 1 else -1
def determinant : (n:Nat)→Matrix (K:=K) n→K
 | 0,_=>1
 | n+1,M=>sumV (fun j=>sign j.val * (M 0 j * determinant n (minor M j)))
-- Recursive bounds avoid needing any library real powers.
def maxDet (B:K):Nat→K
 | 0=>1
 | n+1=>((n+1:Nat):K)*(B*maxDet B n)
def changeDet (B e:K):Nat→K
 | 0=>0
 | n+1=>((n+1:Nat):K)*(e*maxDet B n+B*changeDet B e n)
theorem sign_bound (j:Nat)(x B:K)(h:bounded B x):bounded B (sign j*x):=by
 unfold sign
 by_cases he:j%2=0
 · rw[if_pos he];unfold bounded at *;grind
 · rw[if_neg he];unfold bounded at *;grind
theorem determinant_bound (n:Nat)(M:Matrix (K:=K) n)(B:K)(h:∀i j,bounded B (M i j)):
 bounded (maxDet B n) (determinant n M):=by
 induction n with
 | zero=>unfold determinant maxDet bounded;grind
 | succ n ih=>
   unfold determinant maxDet
   apply bounded_sum
   intro j
   have hm:=ih (minor M j) (fun i k=>h i.succ (skip j k))
   exact sign_bound _ _ _ (bounded_mul _ _ _ _ (h 0 j) hm)
theorem determinant_change_bound (n:Nat)(M N:Matrix (K:=K) n)(B e:K)
 (hM:∀i j,bounded B (M i j))(hN:∀i j,bounded B (N i j))
 (hd:∀i j,bounded e (M i j-N i j)):
 bounded (changeDet B e n) (determinant n M-determinant n N):=by
 induction n with
 | zero=>unfold determinant changeDet bounded;grind
 | succ n ih=>
   simp only[determinant,changeDet]
   let f:Fin (n+1)→K:=fun j=>sign j.val*(M 0 j*determinant n (minor M j))
   let g:Fin (n+1)→K:=fun j=>sign j.val*(N 0 j*determinant n (minor N j))
   have he:sumV f-sumV g=sumV (fun j=>f j-g j):=by
     have he2:(fun j=>f j-g j)=(fun j=>f j+(-1)*g j):=by funext j;grind
     rw[he2,sumV_add,sumV_scale];grind
   change bounded _ (sumV f-sumV g)
   rw[he]
   apply bounded_sum
   intro j
   have hd1:=determinant_bound n (minor M j) B (fun i k=>hM i.succ (skip j k))
   have hd2:=ih (minor M j) (minor N j) (fun i k=>hM i.succ (skip j k)) (fun i k=>hN i.succ (skip j k)) (fun i k=>hd i.succ (skip j k))
   have h1:=bounded_mul _ _ _ _ (hd 0 j) hd1
   have h2:=bounded_mul _ _ _ _ (hN 0 j) hd2
   have h3:=bounded_add _ _ _ _ h1 h2
   have h4:=sign_bound j.val _ _ h3
   unfold f g
   have hEq: sign (K:=K) j.val*(M 0 j*determinant n (minor M j))-sign j.val*(N 0 j*determinant n (minor N j))=
       sign j.val*((M 0 j-N 0 j)*determinant n (minor M j)+N 0 j*(determinant n (minor M j)-determinant n (minor N j))):=by grind
   rw[hEq]
   exact h4

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_first {n:Nat}(f:V (K:=K) (n+1))(h:∀i,i.val≠0→f i=0):sumV f=f 0:=by
 induction n with
 | zero=>
   simp only[sumV]
   grind
 | succ n ih=>
   change sumV (fun i:Fin (n+1)=>f i.castSucc)+f (Fin.last (n+1))=f 0
   have hp:=ih (fun i=>f i.castSucc) (fun i hi=>h i.castSucc hi)
   have hz:=h (Fin.last (n+1)) (by simp)
   rw[hp,hz]
   have hzero:((0:Fin (n+1)).castSucc:Fin (n+2))=0:=by apply Fin.ext;rfl
   rw[hzero];grind
def diagonal {n:Nat}(d:V (K:=K) n):Matrix (K:=K) n:=fun i j=>if i=j then d i else 0
def prodV {n:Nat}(d:V (K:=K) n):K:=match n with
 |0=>1
 |_+1=>d 0*prodV (fun i=>d i.succ)
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem minor_diagonal_zero {n:Nat}(d:V (K:=K) (n+1)):
 minor (diagonal d) 0=diagonal (fun i=>d i.succ):=by
 funext i j
 have he:skip (0:Fin (n+1)) j=j.succ:=by
   unfold skip
   have hn:¬j.val<(0:Fin (n+1)).val:=by simp
   rw[dif_neg hn]
   apply Fin.ext;rfl
 unfold minor
 rw[he]
 unfold diagonal
 by_cases h:i=j
 · subst j;simp
 · have hh:i.succ≠j.succ:=by intro he;exact h (Fin.succ_inj.mp he)
   rw[if_neg hh,if_neg h]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem determinant_diagonal (n:Nat)(d:V (K:=K) n):determinant n (diagonal d)=prodV d:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   simp only[determinant,prodV]
   rw[sum_first _ (fun j hj=>by
     have hne:(0:Fin (n+1))≠j:=by intro h;apply hj;rw[←h];rfl
     unfold diagonal
     rw[if_neg hne]
     grind)]
   rw[minor_diagonal_zero,ih]
   simp[sign,diagonal]
   grind
def power (a:K):Nat→K
 |0=>1
 |n+1=>a*power a n
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem prod_constant (n:Nat)(a:K):prodV (fun _:Fin n=>a)=power a n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp[prodV,power,ih]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem determinant_constant_diagonal (n:Nat)(a:K):
 determinant n (diagonal (fun _:Fin n=>a))=power a n:=by rw[determinant_diagonal,prod_constant]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem change_linear (n:Nat)(B e:K):changeDet B e n=e*changeDet B 1 n:=by
 induction n with
 | zero=>unfold changeDet;grind
 | succ n ih=>simp only[changeDet,ih];grind
theorem maxDet_nonneg (n:Nat)(B:K)(hB:0≤B):0≤maxDet B n:=by
 induction n with
 |zero=>unfold maxDet;grind
 |succ n ih=>
   simp only[maxDet]
   exact OrderedRing.mul_nonneg (by grind) (OrderedRing.mul_nonneg hB ih)
theorem changeDet_nonneg (n:Nat)(B e:K)(hB:0≤B)(he:0≤e):0≤changeDet B e n:=by
 induction n with
 |zero=>unfold changeDet;grind
 |succ n ih=>
   simp only[changeDet]
   have h1:=OrderedRing.mul_nonneg he (maxDet_nonneg n B hB)
   have h2:=OrderedRing.mul_nonneg hB ih
   exact OrderedRing.mul_nonneg (by grind) (by grind)
theorem power_positive (n:Nat)(a:K)(ha:0<a):0<power a n:=by
 induction n with
 |zero=>unfold power;grind
 |succ n ih=>simp only[power];exact OrderedRing.mul_pos ha ih
-- For arbitrary dimension and a>0, an explicit positive perturbation radius
-- guarantees at least half the determinant of a scaled identity.
noncomputable def radius (n:Nat)(B a:K):K:=power a n*(2*(changeDet B 1 n+1))⁻¹
theorem radius_positive (n:Nat)(B a:K)(hB:0≤B)(ha:0<a):0<radius n B a:=by
 unfold radius
 have h:=changeDet_nonneg n B 1 hB (by grind)
 have hdiv:0<2*(changeDet B 1 n+1):=by grind
 exact OrderedRing.mul_pos (power_positive n a ha) (Field.IsOrdered.inv_pos_iff.mpr hdiv)
theorem radius_safe (n:Nat)(B a:K)(hB:0≤B)(ha:0<a):
 2*changeDet B (radius n B a) n≤power a n:=by
 rw[change_linear]
 unfold radius
 let C:=changeDet B 1 n
 have hc:0≤C:=changeDet_nonneg n B 1 hB (by grind)
 have hp:=power_positive n a ha
 have hden:0<2*(C+1):=by grind
 have hinv:0≤(2*(C+1))⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have hcan:(2*(C+1))*(2*(C+1))⁻¹=1:=Field.mul_inv_cancel (by grind)
 have hh:=OrderedRing.mul_le_mul_of_nonneg_right (show 2*C≤2*(C+1) by grind) hinv
 have hfin:=OrderedRing.mul_le_mul_of_nonneg_left (show (2*C)*(2*(C+1))⁻¹≤1 by grind) (show 0≤power a n by grind)
 change 2*(power a n*(2*(C+1))⁻¹*C)≤power a n
 grind
theorem determinant_perturb_identity (n:Nat)(M:Matrix (K:=K) n)(B a:K)
 (ha:0<a)(hB:a≤B)
 (hM:∀i j,bounded B (M i j))
 (hClose:∀i j,bounded (radius n B a) (M i j-diagonal (fun _:Fin n=>a) i j)):
 power a n≤2*determinant n M:=by
 have hB0:0≤B:=by grind
 have hN:∀i j,bounded B (diagonal (fun _:Fin n=>a) i j):=by
   intro i j;unfold diagonal bounded
   by_cases h:i=j
   · rw[if_pos h];grind
   · rw[if_neg h];grind
 have hd:=determinant_change_bound n M _ B _ hM hN hClose
 rw[determinant_constant_diagonal] at hd
 unfold bounded at hd
 have hsafe:=radius_safe n B a hB0 ha
 grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem signed_product (n:Nat)(d:V (K:=K) n)(a:K)(h:∀i,d i=a∨d i= -a):
 prodV d=power a n∨prodV d= -power a n:=by
 induction n with
 | zero=>left;rfl
 | succ n ih=>
   simp only[prodV,power]
   have hz:=h 0
   have hp:=ih (fun i=>d i.succ) (fun i=>h i.succ)
   rcases hz with hz|hz <;> rcases hp with hp|hp <;> rw[hz,hp] <;> grind

theorem determinant_perturb_signed_diagonal (n:Nat)(M:Matrix (K:=K) n)(B a:K)
 (d:V (K:=K) n)(hd:∀i,d i=a∨d i= -a)(ha:0<a)(hB:a≤B)
 (hM:∀i j,bounded B (M i j))
 (hClose:∀i j,bounded (radius n B a) (M i j-diagonal d i j)):
 power a n≤2*determinant n M∨2*determinant n M≤ -power a n:=by
 have hB0:0≤B:=by grind
 have hN:∀i j,bounded B (diagonal d i j):=by
   intro i j;unfold diagonal bounded
   by_cases h:i=j
   · rw[if_pos h]
     rcases hd i with hi|hi <;> rw[hi] <;> grind
   · rw[if_neg h];grind
 have hdiff:=determinant_change_bound n M _ B _ hM hN hClose
 rw[determinant_diagonal] at hdiff
 unfold bounded at hdiff
 have hsafe:=radius_safe n B a hB0 ha
 rcases signed_product n d a hd with hp|hp
 · rw[hp] at hdiff;left;grind
 · rw[hp] at hdiff;right;grind

-- Literal perturbed simplex edge matrix (column j is vertex j minus base).
def edges {n:Nat}(p:V (K:=K) n)(v:Fin n→V (K:=K) n):Matrix (K:=K) n:=fun i j=>v j i-p i

theorem simplex_edge_perturbation (n:Nat)(p:V (K:=K) n)(v:Fin n→V (K:=K) n)
 (B a δ:K)(d:V (K:=K) n)(hd:∀i,d i=a∨d i= -a)
 (ha:0<a)(hB:a+2*δ≤B)(hδ:0≤δ)(hrad:2*δ≤radius n B a)
 (hp:∀i,bounded δ (p i))
 (hv:∀i j,bounded δ (v j i-diagonal d i j)):
 power a n≤2*determinant n (edges p v)∨2*determinant n (edges p v)≤ -power a n:=by
 have hEntry:∀i j,bounded (2*δ) (edges p v i j-diagonal d i j):=by
   intro i j
   have hh:=bounded_add δ δ _ _ (hv i j) (bounded_neg δ (p i) (hp i))
   unfold edges bounded at *
   grind
 have hDiag:∀i j,bounded a (diagonal d i j):=by
   intro i j
   unfold diagonal bounded
   by_cases h:i=j
   · rw[if_pos h]
     rcases hd i with hi|hi <;> rw[hi] <;> grind
   · rw[if_neg h];grind
 have hEntries:∀i j,bounded B (edges p v i j):=by
   intro i j
   have hh:=bounded_add (2*δ) a _ _ (hEntry i j) (hDiag i j)
   unfold bounded at *
   grind
 have hClose:∀i j,bounded (radius n B a) (edges p v i j-diagonal d i j):=by
   intro i j
   have hh:=hEntry i j
   unfold bounded at *
   grind
 exact determinant_perturb_signed_diagonal n _ B a d hd ha (by grind) hEntries hClose
end R141Determinant
#print axioms R141Determinant.bounded_nonneg
#print axioms R141Determinant.bounded_add
#print axioms R141Determinant.bounded_neg
#print axioms R141Determinant.bounded_mul
#print axioms R141Determinant.bounded_sum
#print axioms R141Determinant.sign_bound
#print axioms R141Determinant.determinant_bound
#print axioms R141Determinant.determinant_change_bound

#print axioms R141Determinant.sum_first
#print axioms R141Determinant.minor_diagonal_zero
#print axioms R141Determinant.determinant_diagonal
#print axioms R141Determinant.prod_constant
#print axioms R141Determinant.determinant_constant_diagonal
#print axioms R141Determinant.change_linear
#print axioms R141Determinant.maxDet_nonneg
#print axioms R141Determinant.changeDet_nonneg
#print axioms R141Determinant.power_positive
#print axioms R141Determinant.radius_positive
#print axioms R141Determinant.radius_safe
#print axioms R141Determinant.determinant_perturb_identity

#print axioms R141Determinant.signed_product
#print axioms R141Determinant.determinant_perturb_signed_diagonal
#print axioms R141Determinant.simplex_edge_perturbation
