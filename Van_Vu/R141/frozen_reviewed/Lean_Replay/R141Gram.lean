import R141ScaleCount
namespace R141Gram
open Lean.Grind R141Polar R141Packing R141WeightedNorm R141L2
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_comm {n m:Nat}(f:Fin n→Fin m→K):
 sumV (fun i=>sumV (fun j=>f i j))=sumV (fun j=>sumV (fun i=>f i j)):=by
 induction n with
 | zero=>simp only[sumV];rw[sum_zero]
 | succ n ih=>simp only[sumV];rw[ih,←sumV_add]
theorem sum_sq_nonneg {n:Nat}(a:V (K:=K) n):0≤sumV (fun i=>a i*a i):=by
 have hh:=sum_le (fun _:Fin n=>(0:K)) (fun i=>a i*a i) (fun i=>sq_nonneg (a i));rwa[sum_zero] at hh
def qGram {n:Nat}(G:Fin n→Fin n→K)(a:V (K:=K) n):K:=sumV (fun i=>sumV (fun j=>G i j*a i*a j))
theorem gram_row_bound {n:Nat}(G:Fin n→Fin n→K)(a:V (K:=K) n)(R:K)
 (hG:∀i j,0≤G i j)(hSym:∀i j,G i j=G j i)(hrow:∀i,sumV (G i)≤R):
 qGram G a≤R*sumV (fun i=>a i*a i):=by
 have hpoint:∀i j,2*(G i j*a i*a j)≤G i j*(a i*a i)+G i j*(a j*a j):=by
   intro i j
   have hh:=sq_nonneg (a i-a j)
   unfold sq at hh
   have h1:2*a i*a j≤a i*a i+a j*a j:=by grind
   have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (hG i j)
   grind
 have hsum:=sum_le (fun i=>sumV (fun j=>2*(G i j*a i*a j))) (fun i=>sumV (fun j=>G i j*(a i*a i)+G i j*(a j*a j)))
   (fun i=>sum_le _ _ (hpoint i))
 have hleft:(fun i=>sumV (fun j=>2*(G i j*a i*a j)))=fun i=>2*sumV (fun j=>G i j*a i*a j):=by
   funext i;rw[sumV_scale]
 have hright:(fun i=>sumV (fun j=>G i j*(a i*a i)+G i j*(a j*a j)))=
   fun i=>sumV (fun j=>G i j*(a i*a i))+sumV (fun j=>G i j*(a j*a j)):=by funext i;rw[sumV_add]
 rw[hleft,sumV_scale,hright,sumV_add] at hsum
 have he1:(fun i=>sumV (fun j=>G i j*(a i*a i)))=(fun i=>(a i*a i)*sumV (G i)):=by
   funext i
   have he:(fun j=>G i j*(a i*a i))=(fun j=>(a i*a i)*G i j):=by funext j;grind
   rw[he,sumV_scale]
 have he2:sumV (fun i=>sumV (fun j=>G i j*(a j*a j)))=sumV (fun i=>sumV (fun j=>G i j*(a i*a i))):=by
   rw[sum_comm]
   congr 1;funext i
   congr 1;funext j
   rw[hSym j i]
 rw[he2,he1] at hsum
 have hb:=sum_le (fun i=>(a i*a i)*sumV (G i)) (fun i=>(a i*a i)*R)
   (fun i=>OrderedRing.mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg (a i)))
 have he3:(fun i=>(a i*a i)*R)=(fun i=>R*(a i*a i)):=by funext i;grind
 rw[he3,sumV_scale] at hb
 unfold qGram
 grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilinear_symm {Ω:Type}(P:Volume Ω K)(w f g:Ω→K):bilinear P w f g=bilinear P w g f:=by
 unfold bilinear;congr 1;funext x;grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem bilinear_finite_sum {Ω:Type}(P:Volume Ω K)(w f:Ω→K)(hw:P.valid w)(hf:P.valid f)
 {n:Nat}(F:Fin n→Ω→K)(hF:∀i,P.valid (F i))(a:V (K:=K) n):
 bilinear P w f (fun x=>sumV (fun i=>a i*F i x))=sumV (fun i=>a i*bilinear P w f (F i)):=by
 have hpoint:(fun x=>w x*(f x*sumV (fun i=>a i*F i x)))=
   (fun x=>sumV (fun i=>a i*(w x*(f x*F i x)))):=by
   funext x
   have he:(fun i=>a i*(w x*(f x*F i x)))=(fun i=>(w x*f x)*(a i*F i x)):=by funext i;grind
   rw[he,sumV_scale];grind
 unfold bilinear
 rw[hpoint,finite_sum_integral P _ (fun i=>P.scale (a i) _ (P.mul _ _ hw (P.mul _ _ hf (hF i))))]
 congr 1;funext i;rw[P.linear_scale _ _ (P.mul _ _ hw (P.mul _ _ hf (hF i)))]
noncomputable def gram {Ω:Type}(P:Volume Ω K)(w:Ω→K){n:Nat}(F:Fin n→Ω→K)(i j:Fin n):K:=bilinear P w (F i) (F j)
def synthesize {Ω:Type}{n:Nat}(F:Fin n→Ω→K)(a:V (K:=K) n)(x:Ω):K:=sumV (fun i=>a i*F i x)
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem synthesize_valid {Ω:Type}(P:Volume Ω K){n:Nat}(F:Fin n→Ω→K)(hF:∀i,P.valid (F i))(a:V (K:=K) n):
 P.valid (synthesize F a):=finite_sum_valid P.toDomain _ (fun i=>P.scale _ _ (hF i))
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gram_energy {Ω:Type}(P:Volume Ω K)(w:Ω→K)(hw:P.valid w)
 {n:Nat}(F:Fin n→Ω→K)(hF:∀i,P.valid (F i))(a:V (K:=K) n):
 energy P w (synthesize F a)=qGram (gram P w F) a:=by
 change bilinear P w (synthesize F a) (synthesize F a)=_
 change bilinear P w (synthesize F a) (fun x=>sumV (fun i=>a i*F i x))=_
 rw[bilinear_finite_sum P w _ hw (synthesize_valid P F hF a) F hF a]
 unfold qGram gram
 congr 1;funext i
 rw[bilinear_symm P w _ (F i)]
 unfold synthesize
 rw[bilinear_finite_sum P w (F i) hw (hF i) F hF a,←sumV_scale]
 congr 1;funext j;grind
theorem gram_nonnegative {Ω:Type}(P:Volume Ω K)(w:Ω→K)(hw:P.valid w)(hw0:∀x,0≤w x)
 {n:Nat}(F:Fin n→Ω→K)(hF:∀i,P.valid (F i))(hpos:∀i x,0≤F i x)(i j:Fin n):
 0≤gram P w F i j:=by
 have hh:=P.monotone (fun _=>0) _ (P.const 0) (P.mul _ _ hw (P.mul _ _ (hF i) (hF j)))
     (fun x=>OrderedRing.mul_nonneg (hw0 x) (OrderedRing.mul_nonneg (hpos i x) (hpos j x)))
 rw[I_zero P] at hh;exact hh
def analysis {Ω:Type}(P:Volume Ω K)(w f:Ω→K){n:Nat}(F:Fin n→Ω→K):V (K:=K) n:=fun i=>bilinear P w (F i) f
theorem kernel_gram_operator {Ω:Type}(P:Volume Ω K)(w f:Ω→K)(hw:P.valid w)(hf:P.valid f)(hw0:∀x,0≤w x)
 {n:Nat}(F:Fin n→Ω→K)(hF:∀i,P.valid (F i))(hpos:∀i x,0≤F i x)
 (R:K)(hR:0≤R)(hrow:∀i,sumV (gram P w F i)≤R):
 energy P w (synthesize F (analysis P w f F))≤R*R*energy P w f:=by
 let a:=analysis P w f F
 let b:=synthesize F a
 let T:=sumV (fun i=>a i*a i)
 have hb:=synthesize_valid P F hF a
 have hT:0≤T:=sum_sq_nonneg a
 have hG:=gram_energy P w hw F hF a
 have hrowb:=gram_row_bound (gram P w F) a R (gram_nonnegative P w hw hw0 F hF hpos)
     (fun i j=>bilinear_symm P w _ _) hrow
 have hbound:energy P w b≤R*T:=by unfold b T;rw[hG];exact hrowb
 have hcross:bilinear P w f b=T:=by
   unfold b synthesize
   rw[bilinear_finite_sum P w f hw hf F hF a]
   unfold T a analysis
   congr 1;funext i;rw[bilinear_symm P w f (F i)]
 have hcs:=weighted_cauchy P w f b hw hf hb hw0
 rw[hcross] at hcs
 have hNonneg:=energy_nonnegative P w f hw hf hw0
 have hprod:=OrderedRing.mul_le_mul_of_nonneg_left hbound hNonneg
 have hTbound:T≤R*energy P w f:=by
   by_cases hz:T=0
   · rw[hz];exact OrderedRing.mul_nonneg hR hNonneg
   · have hp:0<T:=by grind
     apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).1
     grind
 have hfinal:=OrderedRing.mul_le_mul_of_nonneg_left hTbound hR
 change energy P w b≤_
 grind
end R141Gram
#print axioms R141Gram.sum_comm
#print axioms R141Gram.sum_sq_nonneg
#print axioms R141Gram.gram_row_bound
#print axioms R141Gram.bilinear_symm
#print axioms R141Gram.bilinear_finite_sum
#print axioms R141Gram.synthesize_valid
#print axioms R141Gram.gram_energy
#print axioms R141Gram.gram_nonnegative
#print axioms R141Gram.kernel_gram_operator
