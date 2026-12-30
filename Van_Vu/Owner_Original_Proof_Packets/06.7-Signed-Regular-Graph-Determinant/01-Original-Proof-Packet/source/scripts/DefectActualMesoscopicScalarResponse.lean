import scripts.DefectActualMesoscopicFiniteBranch
import scripts.DefectActualMesoscopicRemovableGradient
/-! Actual finite scalar tester: Taylor expansion in the graph's own
trace, exact two-directional coefficients and individual |G(q)|-weighted
gradient estimates for the mean slope. -/
noncomputable section
open scoped ComplexConjugate Classical
open Vu.DefectActualMesoscopicCompression Vu.DefectMesoscopicQuadraticCenter
open Vu.DefectActualMesoscopicRemovableGradient Vu.DefectActualMesoscopicRemovableTest
open Vu.DefectActualMesoscopicRemovableTaylor Vu.DefectMesoscopicGlobalTaylor
namespace Vu.DefectActualMesoscopicScalarResponse
def c(d:ℕ)(η:ℝ):ℂ:= -2*(η:ℂ)*Complex.I/(d:ℂ)
def slope(N d:ℕ)(η:ℝ)(w:ℂ):ℂ:=2*A N d η w*c d η-4*J N d η w
def curv(d:ℕ)(η:ℝ):ℂ:=(c d η)^2-4
def resp(N d:ℕ)(η:ℝ)(w:ℂ):ℂ:=star (g (D N d η w))
theorem poly(N d:ℕ)(η:ℝ)(w x:ℂ):
 D N d η (w+x)=D N d η w+slope N d η w*x+curv d η*x^2:=by
 have ha:A N d η (w+x)=A N d η w+c d η*x:=by unfold A c;ring
 have hj:J N d η (w+x)=J N d η w+2*x:=by unfold J;ring
 unfold D detₛ;rw [ha,hj];unfold slope curv;ring
theorem plus(q x y:ℂ):dg q (x+y)=dg q x+dg q y:=by
 have h:lin q (x+y)=lin q x+lin q y:=by unfold lin Vu.DefectMesoscopicGlobalTaylor.inner;rw [star_add];ring
 unfold dg;rw [h];unfold tangent;simp only [Complex.add_re];push_cast;ring
def V(q k x:ℂ):ℂ:=star (dg q (k*x))
def P(q k:ℂ):ℂ:=(V q k 1-Complex.I*V q k Complex.I)/2
def Q(q k:ℂ):ℂ:=(V q k 1+Complex.I*V q k Complex.I)/2
theorem coord(q k x:ℂ):V q k x=P q k*x+Q q k*star x:=by
 have he:k*x=(x.re:ℂ)*(k*1)+(x.im:ℂ)*(k*Complex.I):=by calc
     _=k*((x.re:ℂ)+(x.im:ℂ)*Complex.I):=by rw [Complex.re_add_im]
     _=_:=by ring
 have hv:V q k x=(x.re:ℂ)*V q k 1+(x.im:ℂ)*V q k Complex.I:=by
   unfold V;rw [he,plus,rlin,rlin,star_add,star_mul',star_mul'];simp only [Complex.star_def,Complex.conj_ofReal]
 rw [hv];unfold P Q
 have he':star x=(x.re:ℂ)-(x.im:ℂ)*Complex.I:=by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
 rw [he'];conv_rhs=>arg 1;arg 2;rw [←Complex.re_add_im x]
 ring_nf;simp only [Complex.I_sq];ring
theorem rem(N d:ℕ)(η:ℝ)(w x:ℂ):let q:=D N d η w;let k:=slope N d η w
 ‖resp N d η (w+x)-resp N d η w-(P q k*x+Q q k*star x)‖≤
 (6*‖curv d η‖+30*‖k‖^2)*‖x‖^2:=by
 intro q k;rw [←coord];unfold resp V;rw [←star_sub,←star_sub,norm_star,poly]
 have h:=Vu.DefectActualMesoscopicQuadraticBias.split_bound q (k*x) (curv d η*x^2)
 change ‖g (q+k*x+curv d η*x^2)-g q-dg q (k*x)‖≤_;simp only [norm_mul,norm_pow] at h
 unfold dg;exact h.trans_eq (by ring)
theorem paircap(q k:ℂ)(H:ℂ)(hh:∀x,‖dg q x‖*‖H‖≤50*‖x‖*‖g q‖):
 ‖P q k‖*‖H‖≤50*‖k‖*‖g q‖ ∧‖Q q k‖*‖H‖≤50*‖k‖*‖g q‖:=by
 have h₁:=hh (k*1);have h₂:=hh (k*Complex.I)
 simp only [mul_one] at h₁;simp only [norm_mul,Complex.norm_I,mul_one] at h₂
 have hp:‖P q k‖≤(‖dg q k‖+‖dg q (k*Complex.I)‖)/2:=by
   unfold P;rw [norm_div,Complex.norm_ofNat];apply div_le_div_of_nonneg_right _ (by norm_num)
   simpa only [V,norm_star,norm_mul,Complex.norm_I,one_mul,mul_one] using norm_sub_le (V q k 1) (Complex.I*V q k Complex.I)
 have hq:‖Q q k‖≤(‖dg q k‖+‖dg q (k*Complex.I)‖)/2:=by
   unfold Q;rw [norm_div,Complex.norm_ofNat];apply div_le_div_of_nonneg_right _ (by norm_num)
   simpa only [V,norm_star,norm_mul,Complex.norm_I,one_mul,mul_one] using norm_add_le (V q k 1) (Complex.I*V q k Complex.I)
 constructor
 · nlinarith only [mul_le_mul_of_nonneg_right hp (norm_nonneg H),h₁,h₂]
 · nlinarith only [mul_le_mul_of_nonneg_right hq (norm_nonneg H),h₁,h₂]
theorem charged(q k:ℂ):
 ‖P q k‖*‖h₁ q‖≤50*‖k‖*‖g q‖ ∧‖Q q k‖*‖h₂ q‖≤50*‖k‖*‖g q‖:=
 ⟨(paircap q k (h₁ q) (fun x=>(quotient q x).1)).1,(paircap q k (h₂ q) (fun x=>(quotient q x).2)).2⟩
#print axioms coord
#print axioms rem
#print axioms charged
end Vu.DefectActualMesoscopicScalarResponse
