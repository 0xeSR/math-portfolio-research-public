import ACSKSpectral
import ACSKFirstOrder
import ACSKPad
import ACSKRewiredInput
import ACSKRewireConnected
namespace ACSKGraph
open ACSK Finset
noncomputable section
variable {T:Type*} [Fintype T] [DecidableEq T]

lemma finish_projection (k:ℕ) (a j:T) (choose:TwoDiag T→T) (n:ℕ) (s:FullFactor T) :
  mapL (fullFinish k (fun h=>choose (projection a j h)) n s) (projection a j) =
   finishDiag k a j choose n (projection a j s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [fullFinish,finishDiag,mapL_bindL,←fullStep_projection,bind_map]
    apply congrArg (bindL _)
    funext z
    exact ih z

def preFull {N q k P : ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ)
    (z w:List (ACSK.Group (V N P)×List (V N P))) : FullFactor (V N P) :=
  ⟨postV hN M D z w, [sourceColumn (rewPostU hN M D z) .v, sourceColumn (origG hN M D) .u]⟩

lemma preFull_projection {N q k P : ℕ} (hN:q+4*k<N) (M:ℝ) (D:ℕ)
    (z w:List (ACSK.Group (V N P)×List (V N P))) :
    projection .u (bridgeV hN) (preFull hN M D z w)=preDiag hN M D z w := by
  simp [projection,preFull,preDiag,gramDiag,sourceColumn_sq,origDiag,add_comm]

def fullAfter {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (D n:ℕ) (choose:TwoDiag (V N P)→V N P)
    (zw:List (ACSK.Group (V N P) × List (V N P)) × List (ACSK.Group (V N P) × List (V N P))) :=
  bindL (fullStep k (bridgeV hN) (preFull hN M D zw.1 zw.2))
    (fullFinish k (fun s=>choose (projection .u (bridgeV hN) s)) n)

lemma fullAfter_projection {N q k P:ℕ} (hN:q+4*k<N) (M:ℝ) (D n:ℕ) (choose:TwoDiag (V N P)→V N P)
    (zw:List (ACSK.Group (V N P) × List (V N P)) × List (ACSK.Group (V N P) × List (V N P))) :
    mapL (fullAfter hN M D n choose zw) (projection .u (bridgeV hN))=afterLaw hN M D n choose zw := by
  rw [fullAfter,mapL_bindL]
  simp only [finish_projection]
  rw [←bind_map,fullStep_projection,preFull_projection]

theorem fullGram_failure {N q k P : ℕ} (hN : q+4*k<N) (M : ℝ) (hM:0<M) (D n:ℕ)
    (choose:TwoDiag (V N P)→V N P) (hk:3≤k) (hq:q≤k) (hNM:(N:ℝ)*M≤weak k)
    (K:ℝ) (hK:K<(q:ℝ)/13) :
    prefixBound k q ≤ prob (bindL (joint (P:=P) hN M) (fullAfter hN M D n choose))
       (fun s=>¬relativeGuarantee (origG hN M D) s.columns K) := by
  let B:=bindL (joint (P:=P) hN M) (fullAfter hN M D n choose)
  have he : mapL B (projection .u (bridgeV hN)) = bindL (joint (P:=P) hN M) (afterLaw hN M D n choose) := by
    simp [B,mapL_bindL,fullAfter_projection]
  have hp:=new_factor_endpoint (P:=P) hN M hM D n choose hk hq hNM
  rw [←he,prob_map] at hp
  apply hp.trans
  have hmass : good B := by
    have heq : good (mapL B (projection .u (bridgeV hN))) := by
      rw [he];apply good_bind
      · apply good_bind
        · exact starRecord_good _ _ (fun g hg=>(u_pos_copies hN M (by omega) g hg).1)
        · intro z _;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
      · intro z _;apply good_bind
        · unfold stepDiag;apply good_map;exact starRecord_good _ _ (actual_positive _ _)
        · intro s _;exact finish_good _ _ _ _ _ _
    constructor
    · intro z hz;exact heq.1 (_,z.2) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    · simpa [mass,expect_map] using heq.2
  apply prob_mono B hmass
  intro z _ hw;exact witness_refutes hN M hM D (by omega) z.1 hw K hK
#print axioms fullGram_failure
end
end ACSKGraph
