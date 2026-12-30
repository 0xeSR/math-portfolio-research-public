import SpielmanMesh3DMMGSource
noncomputable section
open Finset Set
namespace Mesh3DProtection.OriginalLFS
inductive QCell | p | q | r | s | pr | rq | qs | sp | face deriving DecidableEq, Fintype
open QCell

def qv (d:ℝ) : Fin 4→V
  | 0=>point3 0 0 3
  | 1=>point3 2 0 3
  | 2=>point3 1 d 3
  | 3=>point3 1 (-1) 3

def mask : QCell→Finset (Fin 4)
  | p=>{0} | q=>{1} | r=>{2} | s=>{3}
  | pr=>{0,2} | rq=>{2,1} | qs=>{1,3} | sp=>{3,0} | QCell.face=>{0,1,2,3}

def qcell (d:ℝ) : QCell→Set V
  | p=>{v|v 0=0∧v 1=0∧v 2=3}
  | q=>{v|v 0=2∧v 1=0∧v 2=3}
  | r=>{v|v 0=1∧v 1=d∧v 2=3}
  | s=>{v|v 0=1∧v 1= -1∧v 2=3}
  | pr=>{v|0≤v 0∧v 0≤1∧0≤v 1∧v 1≤d∧v 1=d*v 0∧v 2=3}
  | rq=>{v|1≤v 0∧v 0≤2∧0≤v 1∧v 1≤d∧v 1=d*(2-v 0)∧v 2=3}
  | qs=>{v|1≤v 0∧v 0≤2∧-1≤v 1∧v 1≤0∧v 1=v 0-2∧v 2=3}
  | sp=>{v|0≤v 0∧v 0≤1∧-1≤v 1∧v 1≤0∧v 1= -v 0∧v 2=3}
  | QCell.face=>{v|0≤v 0∧v 0≤2∧-1≤v 1∧v 1≤d∧-v 0≤v 1∧v 0-2≤v 1∧
       v 1≤d*v 0∧v 1≤d*(2-v 0)∧v 2=3}

lemma coord_abs_le (u v:V)(i:Fin 3):|u i-v i|≤‖u-v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u-v) i

lemma shared_vertex {d:ℝ}(hd:0≤d)(f:QCell)(i:Fin 4)(hi:i∈mask f):qv d i∈qcell d f := by
  cases f <;> fin_cases i <;> simp [mask] at hi <;> simp [qcell,qv,point3] <;> try norm_num <;> try linarith <;> try nlinarith
  case rq.«2» => exact ⟨hd,(mul_one d).symm⟩
  case face.«2» => exact ⟨by linarith,by linarith,by change d≤d*(1:ℝ); rw [mul_one]⟩
  case face.«3» => exact ⟨by linarith,by change (-1:ℝ)≤d*(1:ℝ); rw [mul_one]; linarith⟩

lemma disjoint_masks {d:ℝ}(hd:0≤d){f g:QCell}(h:Disjoint (qcell d f) (qcell d g)):
    Disjoint (mask f) (mask g):=by
  rw [Finset.disjoint_left]
  intro i hi hj
  exact Set.disjoint_left.mp h (shared_vertex hd f i hi) (shared_vertex hd g i hj)

lemma qcell_separation {d:ℝ}(hd:0≤d)(hd1:d≤1){f g:QCell}
    (h:Disjoint (qcell d f) (qcell d g)) {u v:V}
    (hu:u∈qcell d f)(hv:v∈qcell d g):1/2≤‖u-v‖:=by
  have hj:=disjoint_masks hd h
  by_contra! hn
  have hx:=abs_lt.mp ((coord_abs_le u v 0).trans_lt hn)
  have hy:=abs_lt.mp ((coord_abs_le u v 1).trans_lt hn)
  cases f <;> cases g <;> first
    | revert hj; decide
    | simp [qcell] at hu hv; linarith

lemma qcell_box {d:ℝ}(hd:0≤d)(hd1:d≤1)(f:QCell){v:V}(hv:v∈qcell d f):
    0≤v 0∧v 0≤2∧-1≤v 1∧v 1≤1∧v 2=3:=by
  cases f <;> simp [qcell] at hv <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

def upper (d:ℝ):Set V:={v|0≤v 0∧v 0≤2∧0≤v 1∧
  v 1≤d*v 0∧v 1≤d*(2-v 0)∧v 2=3}
def lower :Set V:={v|0≤v 0∧v 0≤2∧v 1≤0∧
  -v 0≤v 1∧v 0-2≤v 1∧v 2=3}
def diagonal :Set V:={v|0≤v 0∧v 0≤2∧v 1=0∧v 2=3}

theorem legal_fan {d:ℝ}(hd:0<d):
    upper d∪lower=qcell d QCell.face ∧ upper d∩lower=diagonal:=by
  constructor
  · ext v
    simp [upper,lower,qcell]
    constructor
    · rintro (h|h)
      · rcases h with ⟨hx,hx2,hy,hup,hup',hz⟩
        have hdy:v 1≤d:=by nlinarith [show 0≤d*(v 0) by positivity]
        exact ⟨hx,hx2,by linarith,hdy,by linarith,by linarith,hup,hup',hz⟩
      · rcases h with ⟨hx,hx2,hy,hl,hl',hz⟩
        exact ⟨hx,hx2,by linarith,by linarith,hl,hl',
          le_trans hy (by positivity),le_trans hy (mul_nonneg hd.le (by linarith)),hz⟩
    · rintro ⟨hx,hx2,hy,hy',hl,hl',hu,hu',hz⟩
      rcases le_total 0 (v 1) with h|h
      · exact Or.inl ⟨hx,hx2,h,hu,hu',hz⟩
      · exact Or.inr ⟨hx,hx2,h,hl,hl',hz⟩
  · ext v
    simp [upper,lower,diagonal]
    constructor
    · rintro ⟨⟨hx,hx2,hy,_,_,hz⟩,⟨_,_,hy',_,_,_⟩⟩
      exact ⟨hx,hx2,le_antisymm hy' hy,hz⟩
    · rintro ⟨hx,hx2,hy,hz⟩
      exact ⟨⟨hx,hx2,by linarith,by rw [hy]; positivity,
        by rw [hy]; exact mul_nonneg hd.le (by linarith),hz⟩,
        ⟨hx,hx2,by linarith,by linarith,by linarith,hz⟩⟩

theorem artificial_distance {d:ℝ}(hd:0≤d):
    qv d 2∈qcell d r ∧ point3 1 0 3∈diagonal ∧
      Disjoint (qcell d r) diagonal ∧ ‖qv d 2-point3 1 0 3‖=d ∨ d=0:=by
  rcases eq_or_lt_of_le hd with he|hp
  · exact Or.inr he.symm
  · apply Or.inl
    refine ⟨by simp [qcell,qv],by simp [diagonal],?_,?_⟩
    · rw [Set.disjoint_left]
      intro x hx hxd
      simp [qcell,diagonal] at hx hxd
      linarith [hx.2.1,hxd.2.2.1]
    · have h:qv d 2-point3 1 0 3=EuclideanSpace.single 1 d:=by
        ext i;fin_cases i <;> simp [qv,point3,EuclideanSpace.single_apply]
      rw [h,EuclideanSpace.norm_single,Real.norm_of_nonneg hd]

#print axioms qcell_separation
#print axioms qcell_box
#print axioms legal_fan
#print axioms artificial_distance
end Mesh3DProtection.OriginalLFS
