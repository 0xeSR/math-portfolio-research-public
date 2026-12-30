import scripts.DefectActualFixedRemoteRows
import scripts.DefectActualPuncturedCrossMoment
/-! Full finite physical many-edge jet with deterministic tree rows.
The squared cost is proportional to the original cross profile,
uniformly on the specified old tree neighborhood, with no unknown norm
of a singly or multiply deleted kernel. -/
noncomputable section
open Matrix LocalLaw
open scoped BigOperators Classical
open Vu.DefectActualEntryCap Vu.DefectActualPairedEntryCap Vu.DefectActualManyEdgeCompletion
  Vu.DefectActualVariableBlockJet Vu.DefectActualVariableRemoteBlocks Vu.DefectActualRemoteJetEnergy
  Vu.DefectActualFixedRemoteRows
namespace Vu.DefectActualFixedRemoteJet
variable {n:ℕ}
local notation "J₀" => Vu.DefectActualPairedEntryCap.J
def coeff (n:ℕ):ℝ:=2*729*(Fintype.card (I n):ℝ)^22+2*1600*(Fintype.card (I n):ℝ)^12
theorem coeff_nonneg (n:ℕ):0≤coeff n:=by unfold coeff;positivity

variable {V:Type*} [Fintype V] [DecidableEq V]
def fixedRem (H:M V) (z:ℂ) (f:I n→V) (h:ℂ) (i j:I n):ℝ:=
  let K:=box f (green H z);let D:=box f (green (H-edges f) z)
  let D₀:=Vu.DefectActualVariableRemoteBlocks.diag (oneCut H z f)
  ‖(D-D₀-(T h:M (I n))*(K-cutBase K)*(T h:M (I n)):M (I n)) i j‖^2
theorem actual (H:M V) (hH:H.IsHermitian) (z:ℂ) (hz:0<z.im) (f:I n→V)
    (m h:ℂ) (ε:ℝ) (hh:‖h‖≤1) (ht:h*(1+m*h)=m) (hε:0≤ε)
    (hs:8*(Fintype.card (I n):ℝ)*ε≤1)
    (he:∀i j,‖green H z (f i) (f j)-K₀ m h i j‖≤ε) (i j:I n) :
    let K:=box f (green H z)
    let E:=K-cutBase K
    fixedRem H z f h i j≤coeff n*ε^2*(∑a,∑b,‖E a b‖^2):=by
  dsimp only
  let K:=box f (green H z);let D:=box f (green (H-edges f) z)
  let D₀:=Vu.DefectActualVariableRemoteBlocks.diag (oneCut H z f);let E:=K-cutBase K
  have hraw:∀a b,‖K a b-K₀ m h a b‖≤ε:=by simpa [K,box_entry] using he
  have hbase:=block_equation H hH z hz f
  have hnear:=fun a b=>(split_old K m h ε hraw a b).1
  have hcap:=cap_of_stability D₀ (cutBase K) m h ε hh ht hε hs hbase hnear
  have hclose:=many_stability D₀ (cutBase K) m h ε hh ht hε (by nlinarith) hbase hnear
  have hreplace:=replace_rows D₀ E h ε hh hε hcap hclose i j
  have hres:=Vu.DefectActualRemoteJetEnergy.actual H hH z hz f m h ε hh ht hε hs he i j
  dsimp only at hres
  let A:=(D-D₀-L D₀ J₀*E*R D₀ J₀) i j
  let U:=(D-D₀-(T h:M (I n))*E*(T h:M (I n)):M (I n)) i j
  have heq : A-U= -((L D₀ J₀*E*R D₀ J₀-(T h:M (I n))*E*(T h:M (I n)):M (I n)) i j):=by
    dsimp only [A,U,Matrix.sub_apply];abel
  have hsq:=Vu.DefectActualPuncturedCrossMoment.square_add A U
  rw [heq,norm_neg] at hsq
  have h1:=mul_le_mul_of_nonneg_left hres (by norm_num : (0:ℝ)≤2)
  have h2:=mul_le_mul_of_nonneg_left hreplace (by norm_num : (0:ℝ)≤2)
  exact hsq.trans ((add_le_add h1 h2).trans_eq (by unfold coeff;dsimp only [E,K];ring))
#print axioms actual
end Vu.DefectActualFixedRemoteJet
