import SmartFinslerGeneral
namespace SmartSupConvolution
open Lean.Grind SmartFinsler SmartFinslerGeneral
variable {K:Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
local instance : NatCast K := Semiring.natCast
def distSq {n:Nat}(x y:V (K:=K) n):K:=dot (sub x y) (sub x y)
def penalty {n:Nat}(eps:K)(z:V (K:=K) n):K:=dot z z*(2*eps)⁻¹
def Bound (M a:K):Prop:= -M≤a∧a≤M
theorem sum_le {n:Nat}(f g:V (K:=K) n)(h:∀i,f i≤g i):sumV f≤sumV g:=by
 induction n with
 |zero=>change (0:K)≤0;grind
 |succ n ih=>
   simp only[sumV]
   have h1:=ih (fun i=>f i.castSucc) (fun i=>g i.castSucc) (fun i=>h i.castSucc)
   have h2:=h (Fin.last n)
   grind
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sum_constant {n:Nat}(a:K):sumV (fun _:Fin n=>a)=(n:K)*a:=by
 induction n with
 |zero=>simp only[sumV];grind
 |succ n ih=>simp only[sumV,ih];grind
theorem square_nonnegative (a:K):0≤a*a:=by
 by_cases h:0≤a
 · exact OrderedRing.mul_nonneg h h
 · have ha:0≤ -a:=by grind
   have hh:=OrderedRing.mul_nonneg ha ha
   grind
theorem distSq_nonnegative {n:Nat}(x y:V (K:=K) n):0≤distSq x y:=by
 unfold distSq dot sub
 have hh:=sum_le (fun _:Fin n=>(0:K)) _ (fun i=>square_nonnegative (x i-y i))
 rwa[sum_zero] at hh
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem self_penalty_zero {n:Nat}(eps:K)(x:V (K:=K) n):penalty eps (sub x x)=0:=by
 unfold penalty
 have h:sub x x=zeroV:=by funext i;unfold sub zeroV;grind
 rw[h,dot_zero];grind
theorem penalty_nonnegative {n:Nat}(eps:K)(heps:0<eps)(x y:V (K:=K) n):0≤penalty eps (sub x y):=by
 have hh:=distSq_nonnegative x y
 have hi:0≤(2*eps)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 exact OrderedRing.mul_nonneg hh hi

-- For every maximizer, the usual displacement estimate d²≤4 ε M.
theorem maximizer_distance {n:Nat}
 (A B:V (K:=K) n→Prop)(u v:V (K:=K) n→K)(eps M:K)(heps:0<eps)
 (hC:SupConvolution A B u v (penalty eps))(hAB:∀x,A x→B x)
 (hU:∀x,B x→Bound M (u x))(x y:V (K:=K) n)
 (hx:A x)(hy:B y)(hmax:u y-penalty eps (sub x y)=v x):
 u x≤v x∧distSq x y≤4*eps*M:=by
 have hself: u x-penalty eps (sub x x)≤v x:=(hC x hx).1 x (hAB x hx)
 rw[self_penalty_zero] at hself
 have h1:=hU x (hAB x hx)
 have h2:=hU y hy
 unfold Bound at h1 h2
 have hpen:penalty eps (sub x y)≤2*M:=by grind
 have hd:penalty eps (sub x y)=distSq x y*(2*eps)⁻¹:=rfl
 rw[hd] at hpen
 have hp:0≤2*eps:=by grind
 have hmul:=OrderedRing.mul_le_mul_of_nonneg_right hpen hp
 have hcan:2*eps*(2*eps)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have he:distSq x y*(2*eps)⁻¹*(2*eps)=distSq x y*(2*eps*(2*eps)⁻¹):=by grind
 rw[he,hcan] at hmul
 exact ⟨by grind,by grind⟩
-- Explicit modulus-of-continuity estimate and actual interior maximizers.
theorem uniform_approx_and_interior {n:Nat}
 (A B O:V (K:=K) n→Prop)(u v:V (K:=K) n→K)(eps M eta rho:K)
 (heps:0<eps)(_heta:0≤eta)(hC:SupConvolution A B u v (penalty eps))
 (hAB:∀x,A x→B x)(hU:∀x,B x→Bound M (u x))
 (hsmall:4*eps*M<rho)
 (hmod:∀x y,B x→B y→distSq x y<rho→u y-u x≤eta)
 (hmargin:∀x y,A x→B y→¬O y→rho≤distSq x y):
 (∀x,A x→u x≤v x∧v x≤u x+eta)∧
 (∀x y,A x→B y→u y-penalty eps (sub x y)=v x→O y):=by
 constructor
 · intro x hx
   obtain ⟨y,hy,hmax⟩:=(hC x hx).2
   obtain ⟨hl,hd⟩:=maximizer_distance A B u v eps M heps hC hAB hU x y hx hy hmax
   have hm:=hmod x y (hAB x hx) hy (by grind)
   have hn:=penalty_nonnegative eps heps x y
   exact ⟨hl,by grind⟩
 · intro x y hx hy hmax
   have hh:=(maximizer_distance A B u v eps M heps hC hAB hU x y hx hy hmax).2
   by_cases ho:O y
   · exact ho
   · have hm:=hmargin x y hx hy ho
     grind

-- Actual squared-distance change on two coordinate boxes.
theorem square_change_coordinate (M d x z y:K)(hM:0≤M)(hd:0≤d)
 (hx:Bound M x)(hz:Bound M z)(hy:Bound M y)(hclose:Bound d (x-z)):
 Bound (4*M*d) ((x-y)*(x-y)-(z-y)*(z-y)):=by
 have hsum:Bound (4*M) (x+z-2*y):=by unfold Bound at *;grind
 have h1:Bound (4*M*d) ((x-z)*(x+z-2*y)):=by
   unfold Bound at *
   by_cases ha:0≤x-z <;> by_cases hb:0≤x+z-2*y
   · have h1:=OrderedRing.mul_le_mul_of_nonneg_left hsum.2 ha
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hclose.2 (show 0≤4*M by grind)
     have hp:=OrderedRing.mul_nonneg ha hb
     have hM:=OrderedRing.mul_nonneg (show 0≤4*M by grind) hd
     grind
   · have hneg:0≤ -(x+z-2*y):=by grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show -(x+z-2*y)≤4*M by grind) ha
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right hclose.2 (show 0≤4*M by grind)
     have hp:=OrderedRing.mul_nonneg ha hneg
     have hM:=OrderedRing.mul_nonneg (show 0≤4*M by grind) hd
     grind
   · have hneg:0≤ -(x-z):=by grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left hsum.2 hneg
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show -(x-z)≤d by grind) (show 0≤4*M by grind)
     have hp:=OrderedRing.mul_nonneg hneg hb
     have hM:=OrderedRing.mul_nonneg (show 0≤4*M by grind) hd
     grind
   · have hnx:0≤ -(x-z):=by grind
     have hny:0≤ -(x+z-2*y):=by grind
     have h1:=OrderedRing.mul_le_mul_of_nonneg_left (show -(x+z-2*y)≤4*M by grind) hnx
     have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show -(x-z)≤d by grind) (show 0≤4*M by grind)
     have hp:=OrderedRing.mul_nonneg hnx hny
     have hM:=OrderedRing.mul_nonneg (show 0≤4*M by grind) hd
     grind
 have he:(x-y)*(x-y)-(z-y)*(z-y)=(x-z)*(x+z-2*y):=by grind
 rwa[he]
theorem distSq_change {n:Nat}(M d:K)(hM:0≤M)(hd:0≤d)(x z y:V (K:=K) n)
 (hx:∀i,Bound M (x i))(hz:∀i,Bound M (z i))(hy:∀i,Bound M (y i))
 (hcl:∀i,Bound d (x i-z i)):
 Bound ((n:K)*(4*M*d)) (distSq x y-distSq z y):=by
 have hp:=fun i=>square_change_coordinate M d (x i) (z i) (y i) hM hd (hx i) (hz i) (hy i) (hcl i)
 have h1:=sum_le (fun i=> (x i-y i)*(x i-y i)-(z i-y i)*(z i-y i)) (fun _:Fin n=>4*M*d) (fun i=>(hp i).2)
 have h2:=sum_le (fun _:Fin n=> -(4*M*d)) (fun i=> (x i-y i)*(x i-y i)-(z i-y i)*(z i-y i)) (fun i=>(hp i).1)
 rw[sum_constant] at h1 h2
 have he:(fun i=> (x i-y i)*(x i-y i)-(z i-y i)*(z i-y i))=(fun i=> (x i-y i)*(x i-y i)+(-1)*((z i-y i)*(z i-y i))):=by funext i;grind
 rw[he,sum_add,sum_scale] at h1 h2
 unfold distSq dot sub Bound
 grind

theorem supconvolution_lipschitz_box {n:Nat}
 (A B:V (K:=K) n→Prop)(u v:V (K:=K) n→K)(eps M d:K)
 (heps:0<eps)(hM:0≤M)(hd:0≤d)
 (hC:SupConvolution A B u v (penalty eps))
 (hA:∀x,A x→∀i,Bound M (x i))(hB:∀x,B x→∀i,Bound M (x i))
 (x z:V (K:=K) n)(hx:A x)(hz:A z)(hcl:∀i,Bound d (x i-z i)):
 Bound ((n:K)*(4*M*d)*(2*eps)⁻¹) (v x-v z):=by
 obtain ⟨y,hy,hm⟩:=(hC x hx).2
 obtain ⟨w,hw,hmw⟩:=(hC z hz).2
 have hz_y: u y-penalty eps (sub z y)≤v z:=(hC z hz).1 y hy
 have hx_w: u w-penalty eps (sub x w)≤v x:=(hC x hx).1 w hw
 have hyBound:=distSq_change M d hM hd x z y (hA x hx) (hA z hz) (hB y hy) hcl
 have hwBound:=distSq_change M d hM hd x z w (hA x hx) (hA z hz) (hB w hw) hcl
 unfold Bound at hyBound hwBound ⊢
 have hInv:0≤(2*eps)⁻¹:=Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right hyBound.1 hInv
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right hwBound.2 hInv
 change u y-distSq x y*(2*eps)⁻¹=v x at hm
 change u w-distSq z w*(2*eps)⁻¹=v z at hmw
 change u y-distSq z y*(2*eps)⁻¹≤v z at hz_y
 change u w-distSq x w*(2*eps)⁻¹≤v x at hx_w
 grind
end SmartSupConvolution
#print axioms SmartSupConvolution.sum_le
#print axioms SmartSupConvolution.sum_constant
#print axioms SmartSupConvolution.square_nonnegative
#print axioms SmartSupConvolution.distSq_nonnegative
#print axioms SmartSupConvolution.self_penalty_zero
#print axioms SmartSupConvolution.penalty_nonnegative
#print axioms SmartSupConvolution.maximizer_distance
#print axioms SmartSupConvolution.uniform_approx_and_interior
#print axioms SmartSupConvolution.square_change_coordinate
#print axioms SmartSupConvolution.distSq_change
#print axioms SmartSupConvolution.supconvolution_lipschitz_box
