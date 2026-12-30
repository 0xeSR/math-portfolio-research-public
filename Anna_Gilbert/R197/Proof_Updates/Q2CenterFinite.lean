import Q2JointPrincipal
import Q2LongDictionary
namespace GilbertQ2CenterFinite
open GilbertQ2Repair GilbertQ2JointReplay GilbertQ2ActualExtrema GilbertQ2LongDictionary
set_option autoImplicit false
set_option maxHeartbeats 4000000

/- A joint layer comprises actual reachable profiles for one fixed
   time, cost, local pending choice and switch direction/weight. -/
def shape (w:Int) (p:P) : Prop := p.db=p.da+w ∧ p.dc=w ∧ p.rb=p.ra-w
instance (w:Int) (p:P) : Decidable (shape w p) := by unfold shape; infer_instance

def upperCandidates (rows:List P) (w u B:Int) : List Int :=
  (rows.filter (fun p=>decide (shape w p ∧ p.rc≤u ∧ p.ra=B))).map (fun p=>p.da+B)
def lowerCandidates (rows:List P) (w u A:Int) : List Int :=
  (rows.filter (fun p=>decide (shape w p ∧ p.rc≤u ∧ p.da=A))).map (fun p=>A+p.ra)

def upperCenter (rows:List P) (w u B:Int) : Int := (upperCandidates rows w u B).max?.getD 0
def lowerCenter (rows:List P) (w u A:Int) : Int := (lowerCandidates rows w u A).min?.getD 0

theorem joint_shape (A B w H:Int) : shape w (joint A B w H) := by simp [shape,joint]

theorem shape_eq (p:P) (w:Int) (h:shape w p) : p=joint p.da p.ra w p.rc := by
  cases p with
  | mk da db dc ra rb rc =>
    simp only [shape,joint] at h ⊢
    rcases h with ⟨h1,h2,h3⟩
    simp [h1,h2,h3]

theorem center_upper_exact (rows:List P) (A B w H u:Int)
    (hp:joint A B w H∈rows) (hH:H≤u)
    (hex:∀ A' H',joint A' B w H'∈rows→H'≤u→A'≤A) :
    upperCenter rows w u B=A+B := by
  have hm:A+B∈upperCandidates rows w u B:=by
    simp only [upperCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq]
    exact ⟨joint A B w H,⟨hp,joint_shape A B w H,hH,rfl⟩,rfl⟩
  have hle:∀ z,z∈upperCandidates rows w u B→z≤A+B := by
    intro z hz
    simp only [upperCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq] at hz
    obtain ⟨p,⟨hm,hs,hu,hb⟩,rfl⟩:=hz
    have he:=shape_eq p w hs
    rw [hb] at he
    have hmem:joint p.da B w p.rc∈rows:=by rw [←he];exact hm
    have ha:=hex p.da p.rc hmem hu
    omega
  have hmax: (upperCandidates rows w u B).max?=some (A+B):=List.max?_eq_some_iff.mpr ⟨hm,hle⟩
  simp [upperCenter,hmax]

theorem center_lower_exact (rows:List P) (A B w H u:Int)
    (hp:joint A B w H∈rows) (hH:H≤u)
    (hex:∀ B' H',joint A B' w H'∈rows→H'≤u→B≤B') :
    lowerCenter rows w u A=A+B := by
  have hm:A+B∈lowerCandidates rows w u A:=by
    simp only [lowerCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq]
    exact ⟨joint A B w H,⟨hp,joint_shape A B w H,hH,rfl⟩,rfl⟩
  have hle:∀ z,z∈lowerCandidates rows w u A→A+B≤z := by
    intro z hz
    simp only [lowerCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq] at hz
    obtain ⟨p,⟨hm,hs,hu,ha⟩,rfl⟩:=hz
    have he:=shape_eq p w hs
    rw [ha] at he
    have hmem:joint A p.ra w p.rc∈rows:=by rw [←he];exact hm
    have hb:=hex p.ra p.rc hmem hu
    omega
  have hmin: (lowerCandidates rows w u A).min?=some (A+B):=List.min?_eq_some_iff.mpr ⟨hm,hle⟩
  simp [lowerCenter,hmin]

def extremum (layers:Nat→List P) (weight:Nat→Int) (side:Bool) (label:Nat) (u fixed:Int) : Int :=
  if side then upperCenter (layers label) (weight label) u fixed else lowerCenter (layers label) (weight label) u fixed

theorem actual_center_dictionary (atoms:List Int) (labels:List Nat)
    (layers:Nat→List P) (weight:Nat→Int) (label:Nat) (A B H u:Int)
    (hl:label∈labels) (hz:0∈atoms)
    (hp:joint A B (weight label) H∈layers label) (hH:H≤u)
    (hu:WordRep atoms 50 u)
    (simple:WordRep atoms 50 A∨WordRep atoms 50 B)
    (upper:∀ A' H',joint A' B (weight label) H'∈layers label→H'≤u→A'≤A)
    (lower:∀ B' H',joint A B' (weight label) H'∈layers label→H'≤u→B≤B') :
    A+B∈centers (words atoms 50) labels (extremum layers weight) := by
  have hmu:=rep_mem_words atoms u 50 hz hu
  rcases simple with ha|hb
  · have he:=center_lower_exact (layers label) A B (weight label) H u hp hH lower
    rw [←he]
    exact center_extreme_mem _ _ _ false label u A hl hmu (rep_mem_words atoms A 50 hz ha)
  · have he:=center_upper_exact (layers label) A B (weight label) H u hp hH upper
    rw [←he]
    exact center_extreme_mem _ _ _ true label u B hl hmu (rep_mem_words atoms B 50 hz hb)

#print axioms center_upper_exact
#print axioms center_lower_exact
#print axioms actual_center_dictionary
end GilbertQ2CenterFinite
