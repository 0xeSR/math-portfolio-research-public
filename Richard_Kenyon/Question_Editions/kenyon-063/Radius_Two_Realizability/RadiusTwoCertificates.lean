import Std
namespace RadiusTwoCertificates

-- Exact rational-angle and separation arithmetic for the displayed configurations.

def gapLists : List (List Rat) :=
  [[80,200/3,200/3,200/3,80], [78,78,78,62,64], [66,66,66,66,96],
   [79,79,79,123/2,123/2], [68,68,100,62,62], [100,65,65,65,65],
   [100,100,80,80]]

theorem all_gap_sums : (gapLists.all (fun gs => decide (gs.sum=360) && gs.all (fun g => decide (g>60)))) = true := by decide +kernel

theorem sine_33_lower : ((314:Rat)/100 * 11/120) - (((22:Rat)/7)*11/120)^3/6 > 7/25 := by decide +kernel

theorem sine_35_lower : ((314:Rat)/100 * 7/72) - (((22:Rat)/7)*7/72)^3/6 > 3/10 := by decide +kernel

theorem cosine_radius_lower : 2*(1-(((22:Rat)/7)/12)^2/2) > 19/10 := by decide +kernel

theorem sqrt3_lower_squared : ((17:Rat)/10)^2 < 3 := by decide +kernel

theorem min_33_distance : 4*((17:Rat)/10)*(19/10)*(7/25)^2 > 1 := by decide +kernel

theorem min_35_distance : 4*(3:Rat)*(3/10)^2 > 1 := by decide +kernel

def profiles : List (List Nat) :=
  (List.range 4).flatMap (fun a => (List.range 4).flatMap (fun b =>
  (List.range 4).flatMap (fun c => (List.range 4).flatMap (fun d =>
  (List.range 4).map (fun e => [a,b,c,d,e])))))

def sortedDesc : List Nat → Bool
  | a::b::xs => decide (a ≥ b) && sortedDesc (b::xs)
  | _ => true

def marked (p : List Nat) : Nat := (p.filter (fun x => x>0)).length

def allowed (p : List Nat) : Bool :=
  sortedDesc p && (if marked p=5 then decide (p.sum≤11) else if marked p=4 then decide (p.sum≤10) else true)

def maxProfiles : List (List Nat) :=
  [[3,2,2,2,2],[3,3,2,2,1],[3,3,3,1,1],[3,3,2,2,0],[3,3,3,1,0],[3,3,3,0,0]]

def dominates (q p : List Nat) : Bool :=
  (List.zip q p).all (fun (x,y) => decide (x≥y))

theorem all_allowed_profiles_dominated :
    (profiles.all (fun p => if allowed p then maxProfiles.any (fun q => dominates q p) else true)) = true := by decide +kernel

#print axioms all_gap_sums
#print axioms sine_33_lower
#print axioms sine_35_lower
#print axioms cosine_radius_lower
#print axioms sqrt3_lower_squared
#print axioms min_33_distance
#print axioms min_35_distance
#print axioms all_allowed_profiles_dominated
end RadiusTwoCertificates
