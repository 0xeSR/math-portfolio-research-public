import scripts.DefectActualMesoscopicBranchRestart
import scripts.DefectActualMesoscopicGraphStationarity
/-! A unit-spaced physical-height grid propagates the positive determinant
branch down to every REAL height simultaneously. The grid lower cutoff
may grow with N; no estimate at a fixed hidden height is used. -/
noncomputable section
open scoped Classical
open Vu.DefectActualMesoscopicBranchRestart Vu.DefectActualMesoscopicGraphStationarity
open Vu.DefectActualMesoscopicCompression Vu.DefectActualMicroscopicTransfer Vu.DefectActualEdgeResolventMoments
namespace Vu.DefectActualMesoscopicGridDescent
theorem down(P:ℕ→Prop)(a b:ℕ)(seed:P b)(next:∀k,a≤k→k<b→P (k+1)→P k):
 ∀k,a≤k→k≤b→P k:=by
 induction b with
 | zero=>
   intro k _ hk
   have h:k=0:=by omega
   simpa only [h] using seed
 | succ b ih=>
   intro k hk hb;by_cases z:k=b+1
   · simpa only [z] using seed
   · exact ih (next b (by omega) (by omega) seed) (fun j hj hj'=>next j hj (by omega)) k hk (by omega)
theorem actual {N d:ℕ}(G:Graph N d)(hn:0<N)(hd:3≤d)(T B:ℕ)(hT:0<T)
 (hstep:1/(T:ℝ)≤rad d/4)(hB:(B:ℝ)/N≤1)
 (hs:(B:ℝ)/N+1/N≤1/10000)(he:252*((B:ℝ)/N+1/N)≤densityZero d*rad d)
 (seed:‖signal G ((B:ℝ)/N)-root d‖≤rad d)
 (grid:∀k:ℕ,T≤k→k<B→A₀ G ((k:ℝ)/N)≤densityZero d*rad d):
 ∀t:ℝ,(T:ℝ)≤t→t≤(B:ℝ)→‖signal G (t/N)-root d‖≤2*rad d:=by
 have hN:0<(N:ℝ):=Nat.cast_pos.mpr hn
 have hT':0<(T:ℝ):=Nat.cast_pos.mpr hT
 have step'(a b:ℝ)(ha:(T:ℝ)≤a)(hab:a≤b)(hg:b-a≤1)(H:‖signal G (b/N)-root d‖≤rad d):
   ‖signal G (a/N)-root d‖≤2*rad d:=by
   have hpa:0<a:=hT'.trans_le ha
   apply step G hd _ _ (div_pos hpa hN) (div_le_div_of_nonneg_right hab hN.le) _ H
   rw [show (b/(N:ℝ)-a/N)/(a/N)=(b-a)/a by field_simp]
   exact (div_le_div_of_nonneg_right hg hpa.le).trans ((one_div_le_one_div_of_le hT' ha).trans hstep)
 have Hgrid:∀k:ℕ,T≤k→k≤B→‖signal G ((k:ℝ)/N)-root d‖≤rad d:=by
   apply down (fun k=>‖signal G ((k:ℝ)/N)-root d‖≤rad d) T B seed
   intro k hk hb prev
   have hk':(T:ℝ)≤k:=by exact_mod_cast hk
   have hk'':(k:ℝ)≤B:=by exact_mod_cast hb.le
   have hp:=div_pos (hT'.trans_le hk') hN
   have hle:=div_le_div_of_nonneg_right hk'' hN.le
   have hnear:=step' (k:ℝ) ((k+1:ℕ):ℝ) hk' (by push_cast;linarith) (by push_cast;linarith) prev
   exact restart hn hd hp.le (hle.trans hB) _ hnear ((norm_nonneg _).trans (Vu.DefectActualMesoscopicMeanSlope.scalar G _ hp).2)
     ((add_le_add_right hle _).trans hs) (by linarith only [he,hle]) (grid k hk hb)
 intro t ht hb
 let k:=⌈t⌉₊
 have htk:t≤(k:ℝ):=Nat.le_ceil t
 have hkb:k≤B:=Nat.ceil_le.mpr hb
 have htk':T≤k:=by exact_mod_cast ht.trans htk
 apply step' t (k:ℝ) ht htk _ (Hgrid k htk' hkb)
 have hlt:(k:ℝ)<t+1:=Nat.ceil_lt_add_one (hT'.trans_le ht).le
 linarith
#print axioms actual
end Vu.DefectActualMesoscopicGridDescent
