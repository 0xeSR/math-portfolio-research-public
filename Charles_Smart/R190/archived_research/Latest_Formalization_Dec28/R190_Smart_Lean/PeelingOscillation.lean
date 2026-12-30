import PeelingProfiles
import SandpileWalk
import SandpileMass
import SmartRealCompactness
namespace PeelingOscillation
open Lean.Grind PeelingTaylor PeelingProfiles PeelingResidual SandpileWalk SandpileField SandpileMass SmartRealCompactness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {K:Type}[Field K][LE K][LT K][Std.IsLinearOrder K][Std.LawfulOrderLT K][OrderedRing K][DecidableLE K]
def UC01 (g:K→K):Prop:=∀e,0<e→∃δ:K,0<δ∧∀s t:K,0≤s→s≤1→0≤t→t≤1→AbsLE (s-t) δ→AbsLE (g s-g t) e
def Bound01 (g:K→K)(M:K):Prop:=∀t,0≤t→t≤1→AbsLE (g t) M
def PrimitiveBound (J:RadialIntegral K)(h:K→K)(C:K):Prop:=
 ∀a b:K,0≤a→a≤b→b≤1→AbsLE (J.I h a b) C
def UniformPrimitiveNull (J:RadialIntegral K)(h:Nat→K→K):Prop:=
 ∀e:K,0<e→Ev (fun N=>PrimitiveBound J (h N) e)
theorem cell_estimate (J:RadialIntegral K)(g h:K→K)(M e η a b:K)
 (hM:0≤M)(he:0≤e)(hη:0≤η)(hab:a≤b)(hH:J.OK h)(hP:J.OK (fun t=>g t*h t))
 (hG:AbsLE (g a) M)(hOsc:AbsLE (J.I h a b) η)
 (hK:∀t,a≤t→t≤b→AbsLE (h t) 1)(hUC:∀t,a≤t→t≤b→AbsLE (g t-g a) e):
 AbsLE (J.I (fun t=>g t*h t) a b) (e*(b-a)+M*η):=by
 let rem:=fun t=>g t*h t+(-g a)*h t
 have hR:J.OK rem:=J.addOK _ _ hP (J.scaleOK h _ hH)
 have hRbd:∀t,a≤t→t≤b→AbsLE (rem t) e:=by
   intro t ht hb
   have h:=mul_two_bounds (g t-g a) (h t) e 1 he (by grind) (hUC t ht hb) (hK t ht hb)
   unfold AbsLE rem at *
   grind
 have hI:=integral_bound J rem a b e hab hR hRbd
 unfold rem at hI
 rw[J.add _ _ _ _ hP (J.scaleOK h _ hH),J.scale _ _ _ _ hH] at hI
 have hC:=mul_two_bounds (g a) (J.I h a b) M η hM hη hG hOsc
 unfold AbsLE at *
 grind
def grid (r s:K)(L j:Nat):K:=r+(s-r)*n j*(n L)⁻¹
theorem grid_zero (r s:K)(L:Nat):grid r s L 0=r:=by unfold grid;rw[n_zero];grind
theorem grid_end (r s:K)(L:Nat)(hL:0<L):grid r s L L=s:=by
 unfold grid
 have h:=Field.mul_inv_cancel (show n (K:=K) L≠0 by have h:=n_pos (K:=K) L hL;grind)
 grind
theorem grid_step (r s:K)(L j:Nat):grid r s L (j+1)-grid r s L j=(s-r)*(n L)⁻¹:=by unfold grid;rw[n_succ];grind
theorem grid_monotone (r s:K)(hrs:r≤s)(L:Nat)(hL:0<L)(i j:Nat)(hij:i≤j):grid r s L i≤grid r s L j:=by
 have h:=n_le (K:=K) i j hij
 have hI:=inv_pos _ (n_pos (K:=K) L hL)
 have h1:=OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤(n (K:=K) L)⁻¹ by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0≤s-r by grind)
 unfold grid
 grind
theorem grid_cell_length (r s:K)(hr:0≤r)(hrs:r≤s)(hs:s≤1)(L:Nat)(hL:0<L)(j:Nat):
 0≤grid r s L (j+1)-grid r s L j∧grid r s L (j+1)-grid r s L j≤(n L)⁻¹:=by
 have hI:=inv_pos _ (n_pos (K:=K) L hL)
 have h1:=OrderedRing.mul_nonneg (show 0≤s-r by grind) (show 0≤(n (K:=K) L)⁻¹ by grind)
 have h2:=OrderedRing.mul_le_mul_of_nonneg_right (show s-r≤1 by grind) (show 0≤(n (K:=K) L)⁻¹ by grind)
 rw[grid_step]
 grind
theorem grid_integral (J:RadialIntegral K)(f:K→K)(hOK:J.OK f)(r s:K)(hrs:r≤s)(L:Nat)(hL:0<L)(j:Nat):
 J.I f r (grid r s L j)=sumN j (fun i=>J.I f (grid r s L i) (grid r s L (i+1))):=by
 induction j with
 |zero=>
   rw[grid_zero,sum_zero]
   have h:=J.congr f (fun _=>f r) r r hOK (J.constOK _) (by
     intro t h1 h2
     have ht:t=r:=by grind
     rw[ht])
   rw[h,J.const _ _ _ (by grind)]
   grind
 |succ j ih=>
   rw[sum_succ,←ih]
   have h1:=grid_monotone r s hrs L hL 0 j (by omega)
   rw[grid_zero] at h1
   have h2:=grid_monotone r s hrs L hL j (j+1) (by omega)
   exact J.interval _ _ _ _ h1 h2 hOK
theorem sum_abs_bounds (j:Nat)(f b:Nat→K)(h:∀i,i<j→AbsLE (f i) (b i)):
 AbsLE (sumN j f) (sumN j b):=by
 induction j with
 |zero=>rw[sum_zero,sum_zero];exact ⟨by grind,by grind⟩
 |succ j ih=>
   rw[sum_succ,sum_succ]
   have h1:=ih (fun i hi=>h i (by omega))
   have h2:=h j (by omega)
   unfold AbsLE at *
   grind
theorem weighted_primitive_bound (J:RadialIntegral K)(g h:K→K)(M e δ η:K)(L:Nat)(hL:0<L)
 (hM:0≤M)(he:0≤e)(hη:0≤η)(hFine:(n L)⁻¹≤δ)
 (hG:Bound01 g M)(hH:Bound01 h 1)(hOK:J.OK h)(hP:J.OK (fun t=>g t*h t))
 (hOsc:PrimitiveBound J h η)
 (hUC:∀s t:K,0≤s→s≤1→0≤t→t≤1→AbsLE (s-t) δ→AbsLE (g s-g t) e)
 (r s:K)(hr:0≤r)(hrs:r≤s)(hs:s≤1):
 AbsLE (J.I (fun t=>g t*h t) r s) (e+M*η*n L):=by
 let t:=grid r s L
 have hT:∀i,i≤L→0≤t i∧t i≤1:=by
   intro i hi
   have h1:=grid_monotone r s hrs L hL 0 i (by omega)
   have h2:=grid_monotone r s hrs L hL i L hi
   rw[grid_zero] at h1
   rw[grid_end _ _ _ hL] at h2
   exact ⟨by dsimp[t];grind,by dsimp[t];grind⟩
 let f:Nat→K:=fun j=>J.I (fun t=>g t*h t) (t j) (t (j+1))
 let bd:Nat→K:=fun j=>e*(t (j+1)-t j)+M*η
 have hCells:∀j,j<L→AbsLE (f j) (bd j):=by
   intro j hj
   have h1:=hT j (by omega)
   have h2:=hT (j+1) (by omega)
   have h3:=grid_monotone r s hrs L hL j (j+1) (by omega)
   have hLength:=grid_cell_length r s hr hrs hs L hL j
   change t j≤t (j+1) at h3
   change 0≤t (j+1)-t j∧t (j+1)-t j≤(n L)⁻¹ at hLength
   exact cell_estimate J g h M e η (t j) (t (j+1)) hM he hη h3 hOK hP
      (hG _ h1.1 h1.2) (hOsc _ _ h1.1 h3 h2.2)
      (fun v hv hv'=>hH v (by grind) (by grind))
      (fun v hv hv'=>hUC v (t j) (by grind) (by grind) h1.1 h1.2 ⟨by grind,by grind⟩)
 have hSum:=sum_abs_bounds L f bd hCells
 have hI:=grid_integral J (fun t=>g t*h t) hP r s hrs L hL L
 rw[grid_end _ _ _ hL] at hI
 change J.I (fun t=>g t*h t) r s=sumN L f at hI
 rw[←hI] at hSum
 have hTel:=telescope (K:=K) L 0 t
 simp only[Nat.zero_add] at hTel
 have hB:sumN L bd=e*(s-r)+M*η*n L:=by
   unfold bd
   rw[sum_add,sum_scale,sum_const]
   have heq:(fun i=>t (i+1)-t i)=(fun i=>(-1:K)*(t i-t (i+1))):=by funext i;grind
   rw[heq,sum_scale,hTel]
   dsimp[t]
   rw[grid_zero,grid_end _ _ _ hL]
   grind
 rw[hB] at hSum
 have hBound:=OrderedRing.mul_le_mul_of_nonneg_left (show s-r≤1 by grind) he
 unfold AbsLE at *
 grind
theorem nat_cofinal (sup:SupExists (K:=K))(a:K):∃L:Nat,a<n (K:=K) L:=by
 by_cases h:∃L:Nat,a<n (K:=K) L
 · exact h
 · exfalso
   let S:K→Prop:=fun x=>∃L:Nat,n (K:=K) L=x
   have hne:∃x,S x:=⟨n 0,0,rfl⟩
   have hB:∃M,∀x,S x→x≤M:=by
     refine ⟨a,?_⟩
     intro x hx
     obtain ⟨L,hL⟩:=hx
     rw[←hL]
     by_cases hh:n (K:=K) L≤a
     · exact hh
     · exfalso;exact h ⟨L,by grind⟩
   obtain ⟨b,hb,hNear⟩:=sup S hne hB
   have he:0<(2:K)⁻¹:=inv_pos _ (by grind)
   obtain ⟨x,hx,hxNear⟩:=hNear (2:K)⁻¹ he
   obtain ⟨L,hL⟩:=hx
   have h1:=hb (n (K:=K) (L+1)) ⟨L+1,rfl⟩
   rw[n_succ,hL] at h1
   have hcan:(2:K)*(2:K)⁻¹=1:=Field.mul_inv_cancel (by grind)
   grind
theorem fine_grid (sup:SupExists (K:=K))(δ:K)(hδ:0<δ):∃L:Nat,0<L∧(n (K:=K) L)⁻¹≤δ:=by
 obtain ⟨L,h⟩:=nat_cofinal sup δ⁻¹
 have hI:=inv_pos _ hδ
 have hP:0<n (K:=K) L:=by grind
 have hL:0<L:=by
   by_cases hz:L=0
   · rw[hz,n_zero] at hP;grind
   · omega
 have hLI:=inv_pos _ hP
 have hC:=Field.mul_inv_cancel (show δ≠0 by grind)
 have hD:=Field.mul_inv_cancel (show n (K:=K) L≠0 by grind)
 have hM:=OrderedRing.mul_lt_mul_of_pos_right h (OrderedRing.mul_pos hδ hLI)
 have e1:δ⁻¹*(δ*(n (K:=K) L)⁻¹)=(n (K:=K) L)⁻¹:=by grind
 have e2:n (K:=K) L*(δ*(n (K:=K) L)⁻¹)=δ:=by grind
 rw[e1,e2] at hM
 exact ⟨L,hL,by grind⟩
theorem uniform_weighted_null (sup:SupExists (K:=K))(J:RadialIntegral K)(g:K→K)(h:Nat→K→K)(M:K)
 (hM:0≤M)(hg:Bound01 g M)(hUC:UC01 g)(hh:∀N,Bound01 (h N) 1)
 (hOK:∀N,J.OK (h N))(hP:∀N,J.OK (fun t=>g t*h N t))(hn:UniformPrimitiveNull J h):
 UniformPrimitiveNull J (fun N t=>g t*h N t):=by
 intro e he
 have he2:0<e/2:=div_pos _ _ he (by grind)
 obtain ⟨δ,hδ,hcont⟩:=hUC (e/2) he2
 obtain ⟨L,hL,hFine⟩:=fine_grid sup δ hδ
 let η:=e/(2*(M+1)*n (K:=K) L)
 have hML:0<2*(M+1)*n (K:=K) L:=OrderedRing.mul_pos (by grind) (n_pos (K:=K) L hL)
 have hEta:0<η:=div_pos _ _ he hML
 obtain ⟨N,hN⟩:=hn η hEta
 refine ⟨N,?_⟩
 intro m hm r s hr hrs hs
 have h:=weighted_primitive_bound J g (h m) M (e/2) δ η L hL hM (by grind) (by grind) hFine hg (hh m) (hOK m) (hP m) (hN m hm) hcont r s hr hrs hs
 have hCan:η*(2*(M+1)*n (K:=K) L)=e:=Field.div_mul_cancel (by grind)
 have hLeak:0≤η*n (K:=K) L:=OrderedRing.mul_nonneg (by grind) (n_nonneg (K:=K) L)
 unfold AbsLE at *
 grind
theorem primitive_from_antiderivative (J:RadialIntegral K)(h:Nat→K→K)(A:Nat→K→K)
 (C:K)(hC:0≤C)(hA:∀N,Bound01 (A N) C)
 (hFTC:∀N a b,0≤a→a≤b→b≤1→J.I (h N) a b=(A N b-A N a)*(n (N+1))⁻¹)
 (sup:SupExists (K:=K)):
 UniformPrimitiveNull J h:=by
 intro e he
 let δ:=e/(2*(C+1))
 have hD:0<δ:=div_pos _ _ he (by grind)
 obtain ⟨L,hL,hFine⟩:=fine_grid sup δ hD
 refine ⟨L,?_⟩
 intro N hN a b ha hab hb
 have hN1:0<N+1:=by omega
 have hLeb:=n_le (K:=K) L (N+1) (by omega)
 have hLPos:=n_pos (K:=K) L hL
 have hNPos:=n_pos (K:=K) (N+1) hN1
 have hLi:=inv_pos _ hLPos
 have hNi:=inv_pos _ hNPos
 have hLC:=Field.mul_inv_cancel (show n (K:=K) L≠0 by grind)
 have hNC:=Field.mul_inv_cancel (show n (K:=K) (N+1)≠0 by grind)
 have hM:=OrderedRing.mul_le_mul_of_nonneg_right hLeb (show 0≤(n (K:=K) L)⁻¹*(n (K:=K) (N+1))⁻¹ from OrderedRing.mul_nonneg (by grind) (by grind))
 have he1:n (K:=K) L*((n L)⁻¹*(n (N+1))⁻¹)=(n (N+1))⁻¹:=by grind
 have he2:n (K:=K) (N+1)*((n L)⁻¹*(n (N+1))⁻¹)=(n L)⁻¹:=by grind
 rw[he1,he2] at hM
 have hB:AbsLE (A N b-A N a) (2*C):=by
   have ha':=hA N a ha (by grind)
   have hb':=hA N b (by grind) hb
   unfold AbsLE at *
   grind
 have hR:=mul_bound ((n (K:=K) (N+1))⁻¹) _ _ (by grind) hB
 have hR2:=OrderedRing.mul_le_mul_of_nonneg_right (show (n (K:=K) (N+1))⁻¹≤δ by grind) (show 0≤2*C by grind)
 have hCan:δ*(2*(C+1))=e:=Field.div_mul_cancel (by grind)
 rw[hFTC N a b ha hab hb]
 unfold AbsLE at *
 grind
#print axioms cell_estimate
#print axioms grid_zero
#print axioms grid_end
#print axioms grid_step
#print axioms grid_monotone
#print axioms grid_cell_length
#print axioms grid_integral
#print axioms sum_abs_bounds
#print axioms weighted_primitive_bound
#print axioms nat_cofinal
#print axioms fine_grid
#print axioms uniform_weighted_null
#print axioms primitive_from_antiderivative
end PeelingOscillation

