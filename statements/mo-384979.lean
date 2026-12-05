import Mathlib

/-!
# Knots woven over a polyhedron

Source: https://mathoverflow.net/questions/384979
Credit: @RGerhardt-Pressmind

The source distinguishes decorated projections by proper rotations, not by arbitrary
knot isotopy. The general orbit formula applies to the actual finite set of allowed
decorated circuits, with its rotation action. The explicit cube calculation retains the
90-degree turn and the two alternating crossing assignments in the pictured clasp.
A circuit is unoriented and has no distinguished starting edge. Distinct presentations of
a nontrivial knot are witnessed by reflection in x combined with reversal of the normal
height (one orientation-preserving half-turn in the x-height plane of S³).
-/

namespace OMA.S_mo_384979

/-- The diagram space X fibres over the admissible paths P. At each rotation count
fixed diagrams separately in each path fibre; a moving path contributes zero. -/
def orbitFormula : Prop :=
  ∀ (G P X : Type) [Group G] [Fintype G] [MulAction G X] [MulAction G P]
    [Fintype X] [Fintype P] [DecidableEq P]
    [∀ g : G, Fintype (MulAction.fixedBy X g)] [Fintype (Quotient (MulAction.orbitRel G X))]
    (path : X → P), (∀ (g : G) (x : X), path (g • x) = g • path x) →
    (∑ g : G, ∑ p : P, Fintype.card {x : MulAction.fixedBy X g // path x.val = p}) =
      Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G

/-- The six face normals are +x,-x,+y,-y,+z,-z. Neighbours are in outward positive order. -/
def sides : List (List ℕ) := [[2,4,3,5],[2,5,3,4],[0,5,1,4],[0,4,1,5],[0,2,1,3],[0,3,1,2]]

def around (f : ℕ) := sides[f]!

def bit (s i : ℕ) := (s / 2^i) % 2

def faceSide (f k : ℕ) := (around f)[k % 4]!

/-- A set bit shifts the pairs of consecutive sides by one. -/
def nextEdge (s : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  let (a,b) := e
  let k := (around b).idxOf a
  let m := bit s b
  (b, faceSide b (((k+4-m)%4 ^^^ 1) + m))

/-- The component containing the edge from +x to +y must use all twelve edges. -/
def circuit (s : ℕ) : Bool := Id.run do
  let start := (0,2)
  let mut e := start
  for i in List.range 12 do
    e := nextEdge s e
    if e == start then return i == 11
  return false

/-- A rotation is determined by the image of +x and the cyclic position of the image
of +y. Their positively oriented cross product is the image of +z. -/
def rotations : List (List ℕ) :=
  (List.range 6).flatMap fun x => (List.range 4).map fun k =>
    let y := faceSide x k
    let z := faceSide x (k+1)
    [x,x ^^^ 1,y,y ^^^ 1,z,z ^^^ 1]

def moveBits (r : List ℕ) (s : ℕ) :=
  (List.range 6).foldl (fun out f => out + bit s f * 2^r[f]!) 0

def movePath (r : List ℕ) (s : ℕ) (reflect : Bool := false) :=
  (List.range 6).foldl (fun out f =>
    let a := r[faceSide f (bit s f + if reflect then 1 else 0)]!
    out + ((around r[f]!).idxOf a % 2) * 2^r[f]!) 0

def paths := (List.range 64).filter circuit

def representatives := paths.filter fun s => rotations.all fun r => s ≤ movePath r s

/-- Local crossing bit: on both arcs oriented in boundary-cyclic order, the first crossing
is over (bit zero) or under (bit one). Proper rotations preserve this convention. -/
def decorations (s : ℕ) : List ℕ :=
  let stab := rotations.filter fun r => movePath r s == s
  (List.range 64).filter fun t => stab.all fun r => t ≤ moveBits r t

/-- Black corners are the four cube corners with positive sign product. Each face
gives the edge of K₄ joining its two black corners, with this ordering. -/
def blackEdges : List (ℕ × ℕ) := [(2,3),(0,1),(1,3),(0,2),(0,3),(1,2)]

def weight (s : ℕ) := ((List.range 6).filter fun f => bit s f == 1).length

def tetraTree (s : ℕ) : Bool := Id.run do
  if weight s != 3 then return false
  let mut seen := [0]
  for _ in List.range 3 do
    for f in List.range 6 do
      let (a,b) := blackEdges[f]!
      if bit s f == 1 && (seen.contains a || seen.contains b) then seen := a :: b :: seen
  return (List.range 4).all seen.contains

def tetraTrees := (List.range 64).filter tetraTree

/-- Absolute Goeritz cofactor of the pictured diagram after series/parallel elimination.
See the derivation in the proof file. Face mask 51 records the black-corner first pair. -/
def determinant (s t : ℕ) : ℕ :=
  let A := s ^^^ 51
  let B := A ^^^ 63
  (tetraTrees.foldl (fun (total : ℤ) h =>
    let magnitude : ℤ := 2 ^ (weight B + 2 * weight (h &&& A) - 3)
    if weight (h &&& (t ^^^ B)) % 2 == 0 then total + magnitude else total - magnitude) 0).natAbs

def mirrorX : List ℕ := [1,0,2,3,4,5]

/-- Every listed path class has a representative in this list. Testing all its 64 twist
assignments includes all decorated rotation classes. The x-height half-turn preserves the
absolute knot type and takes (1,0) to a member of the distinct path class represented by 7. -/
theorem main : orbitFormula ∧ paths.length = 16 ∧ representatives = [1,7,22] ∧
    representatives.map (fun s => (decorations s).length) = [24,24,16] ∧
    (representatives.map (fun s => (decorations s).length)).sum = 64 ∧
    (representatives.all fun s => (List.range 64).all fun t => 5 ≤ determinant s t) = true ∧
    determinant 1 0 = 21 ∧ determinant 7 0 = 21 ∧
    (rotations.any fun r => movePath r (movePath mirrorX 1 true) == 7) = true := by
  sorry

end OMA.S_mo_384979
