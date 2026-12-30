import Std
namespace TrimerFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Tile := Nat × Nat × Nat
abbrev Cert := Nat × Nat × Nat × List Tile
def maskBit (i : Nat) : Nat := 1 <<< i
def has (mask i : Nat) : Bool := mask.testBit i
def bits (k m : Nat) : Nat := ((List.range k).filter (fun i => has m i)).length
def dist (w a b : Nat) : Nat :=
  let ax := a % w; let ay := a / w
  let bx := b % w; let byy := b / w
  (ax-bx)+(bx-ax)+(ay-byy)+(byy-ay)
def perpendicular (w a b : Nat) : Bool :=
  (a % w != b % w) && (a / w != b / w)
def tileOK (w : Nat) (bent : Bool) (t : Tile) : Bool :=
  let (a,b,c) := t
  let middle (x y z : Nat) : Bool :=
    (dist w x y == 1) && (dist w y z == 1) &&
    (!bent || perpendicular w x z)
  a != b && b != c && a != c &&
   (middle a b c || middle b a c || middle a c b)
def tileBits (t : Tile) : Nat := maskBit t.1 ||| maskBit t.2.1 ||| maskBit t.2.2
def cover (w : Nat) (bent : Bool) : Nat → List Tile → Bool
  | left, [] => left == 0
  | left, t :: ts =>
    let mask := tileBits t
    tileOK w bent t && (left &&& mask == mask) && cover w bent (left ^^^ mask) ts
def sideOK (H I lo : Nat) (bent : Bool) (c : Cert) : Bool :=
  let (h,m,n,ts) := c
  lo ≤ h && h ≤ H && m < 2^I && m < 2^h && n < 2^I &&
  ((h - bits I m + bits I n) % 3 == 0) &&
  ts.all (fun t => min t.1 (min t.2.1 t.2.2) < H) &&
  cover H bent (((2^h-1) ^^^ m) ||| (n <<< H)) ts
def safe (bent : Bool) (m : Nat) : Bool :=
  !bent || (m != 19 && m != 21 && m != 22)
def inCorner (H W m : Nat) : Nat :=
  (List.range W).foldl (fun a j => if has m j then a ||| maskBit (H*j+H-1) else a) 0
def cornerOK (H W : Nat) (bent : Bool) (c : Cert) : Bool :=
  let (hole,m,n,ts) := c
  hole ≤ 1 && m < 2^W && n < 2^W && safe bent n &&
  ((H*H-hole-bits W m+bits W n)%3 == 0) &&
  let core := (2^(H*H)-1) ^^^ (if hole == 0 then 0 else maskBit (H*H-1))
  cover H bent ((core ^^^ inCorner H W m) ||| (n <<< (H*H))) ts
def key (c : Cert) : Nat × Nat × Nat := (c.1,c.2.1,c.2.2.1)
def sideKeys (I lo H : Nat) (rows : List (List Nat)) : List (Nat × Nat × Nat) :=
  (List.range (H+1-lo)).flatMap (fun i =>
    (List.range (2^I)).flatMap (fun m =>
      ((List.range (2^I)).filter (fun n => has ((rows[i]!).getD m 0) n)).map
        (fun n => (lo+i,m,n))))
def cornerKeys (H W : Nat) (bent : Bool) : List (Nat × Nat × Nat) :=
  (List.range 2).flatMap (fun hole =>
   (List.range (2^W)).flatMap (fun m =>
    ((List.range (2^W)).filter (fun n =>
      safe bent n && ((H*H-hole-bits W m+bits W n)%3 == 0))).map
       (fun n => (hole,m,n))))
def applyRow (I : Nat) (S : Nat) (row : List Nat) : Nat :=
  (List.range (2^I)).foldl (fun a m => if has S m then a ||| row.getD m 0 else a) 0
def start (W : Nat) (bent : Bool) (r : Nat) : Nat :=
  (List.range (2^W)).foldl (fun a m =>
    if safe bent m && (bits W m)%3 == r then a ||| maskBit m else a) 0
def automatonOK (I W : Nat) (bent : Bool) (rows : List (List Nat)) (states : List Nat) : Bool :=
  (List.range 3).all (fun r => states.contains (start W bent r)) &&
  states.all (fun s => (s &&& (2^(2^W)-1) != 0) &&
    rows.all (fun row => states.contains (applyRow I s row)))
end TrimerFrame
