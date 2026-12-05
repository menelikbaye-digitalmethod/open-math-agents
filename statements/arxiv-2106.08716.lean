import Mathlib

/-!
# A class in `Fl(6, ℂ)` with no transverse Weyl translates

Source: https://arxiv.org/abs/2106.08716, Conjecture 1.3 and §4.2.

The code uses zero-based indices. To use three opposite Schubert varieties,
write the paper's `(u,v,w)` as `(u,v,w₀w)`. Every complementary-dimensional
transverse intersection of Weyl translates is finite and invariant under the
connected diagonal torus. All its points must therefore be coordinate flags.
The top Schubert cup product counts these points with multiplicity one, so a
class with positive top cup product must admit at least one such flag.

At a coordinate flag `z` of an opposite Schubert variety `X^v`, membership is
`v ≤ z` in Bruhat order. The tangent space in the coordinate chart of `z` is a
sum of the 15 distinct root lines indexed by pairs `i < j`. The line `(i,j)`
is present precisely when `v ≤ z (i j)`: along that root curve the only new
Plücker coordinate in each affected size is linear in the curve parameter.
A Weyl translate changes `z` to its preimage but leaves the position-pair
labels of the root lines unchanged. Thus, for transversality, the masks of
missing lines must partition all 15 pairs, with each mask having the
codimension of its Schubert variety. We rule this out for the entire class,
even allowing every member to split across disconnected simple-root supports
in all three positions. The top cup product is computed by Schubert
polynomials and the long divided difference in the coinvariant presentation.
-/

namespace OMA.S_arxiv_2106_08716

abbrev Permutation := List ℕ
abbrev Triple := List Permutation

/-- A permutation is recorded in one-line notation on `0, …, 5`. -/
def identity : Permutation := List.range 6

def swap (w : Permutation) (i j : ℕ) : Permutation :=
  identity.map fun k => if k == i then w[j]! else if k == j then w[i]! else w[k]!

def pairs : List (ℕ × ℕ) :=
  identity.flatMap fun i => (identity.drop (i + 1)).map fun j => (i, j)

def length (w : Permutation) : ℕ :=
  (pairs.filter fun (i, j) => w[j]! < w[i]!).length

/-- A base-16 encoding of the cumulative permutation rank matrix. The
entry `(k,l)` counts positions at most `k` with value at most `l`. A
permutation point `(i,v)` contributes one to each digit weakly southeast. -/
def rankContribution (i v : ℕ) : ℕ :=
  ((16 ^ (6 - v) - 1) / 15) * 16 ^ v *
    ((16 ^ (6 * (6 - i)) - 1) / (16 ^ 6 - 1)) * 16 ^ (6 * i)

def rankMatrix (w : Permutation) : ℕ :=
  w.zipIdx.foldl (fun code (v, i) => code + rankContribution i v) 0

def guardDigits : ℕ := 8 * ((16 ^ 36 - 1) / 15)

/-- Bruhat order is reverse coordinatewise order on rank matrices. Each
rank digit is at most 6, so adding guard digits before subtraction avoids
borrowing and tests all coordinate inequalities in one operation. -/
def compareRank (x y : ℕ) : Bool :=
  ((guardDigits + x - y) &&& guardDigits) == guardDigits

/-- Each bit is a position pair whose root direction is missing. -/
def normalMask (vRank zRank : ℕ) (z : Permutation) : ℕ :=
  pairs.zipIdx |>.foldl (fun mask ((i, j), bit) =>
    let a := z[i]!
    let b := z[j]!
    let swapped := zRank + rankContribution i b + rankContribution j a -
      rankContribution i a - rankContribution j b
    if compareRank vRank swapped then mask else mask + 2 ^ bit) 0

def maskSize (mask : ℕ) : ℕ :=
  ((List.range 15).filter fun i => mask.testBit i).length

/-- Possible normal masks over smooth coordinate flags of the translated variety. -/
def normalMasksOn (v : Permutation) (flags : List Permutation) : List ℕ :=
  let vRank := rankMatrix v
  let codimension := length v
  (flags.filterMap fun z =>
    let zRank := rankMatrix z
    if compareRank vRank zRank then
      let mask := normalMask vRank zRank z
      if maskSize mask = codimension then some mask else none
    else none).eraseDups

/-- The coordinate flags, grouped by their first two values. -/
def flagsInBlock (b : Fin 36) : List Permutation :=
  let i := b.val / 6
  let j := b.val % 6
  if i == j then [] else
    ((identity.filter fun k => k != i && k != j).permutations').map (fun w => i :: j :: w)

def normalMasks (v : Permutation) : List ℕ :=
  (List.finRange 36).flatMap fun b => normalMasksOn v (flagsInBlock b)

/-- Search for disjoint normal masks covering the 15 root lines. -/
def partitions (choices : List (List ℕ)) (remaining : ℕ) : Bool :=
  match choices with
  | [] => remaining == 0
  | masks :: rest => masks.any fun mask =>
      mask &&& remaining == mask && partitions rest (remaining ^^^ mask)

def canBeTransverse (factors : List Permutation) : Bool :=
  let ordered := factors.mergeSort fun u v => decide (length v ≤ length u)
  partitions (ordered.map normalMasks) (2 ^ 15 - 1)

def normalize (xs : Triple) : Triple := xs.mergeSort

def diagramAutomorphism (w : Permutation) : Permutation :=
  w.reverse.map fun i => 5 - i

def hasDescent (w : Permutation) (i : ℕ) : Bool := w[i+1]! < w[i]!

/-- Class moves from §4.2, modulo permutation of the three factors.
The recurrence transfers a right descent from its unique holder to either
of the other two factors. We allow all these transfers, including those
outside the paper's Bruhat inequalities, for a larger exclusion search. -/
def neighbors (ws : Triple) : List Triple :=
  normalize (ws.map diagramAutomorphism) :: (List.range 5).flatMap fun i =>
    match ws.zipIdx.partition (fun (w, _) => hasDescent w i) with
    | ([(_, source)], ascents) => ascents.map fun (_, target) =>
        normalize (ws.zipIdx.map fun (w, j) =>
          if j == source || j == target then swap w i (i+1) else w)
    | _ => []

/-- A cut is a missing simple root in the permutation's Coxeter support. -/
def supportIntervals (w : Permutation) : List (ℕ × ℕ) :=
  let cuts := 0 :: ((List.range 5).map (· + 1)).filter
    (fun k => (w.take k).all (fun j => decide (j < k))) ++ [6]
  (cuts.zip cuts.tail).filter fun (a, b) => a + 1 < b

def supportSplits (w : Permutation) : List (List Permutation) :=
  [[w], (supportIntervals w).map fun (a, b) =>
    identity.map fun i => if a ≤ i ∧ i < b then w[i]! else i]

/-- The class in this counterexample has at most two support components
in each constituent, so these are all the possible splittings. -/
def splittings (ws : Triple) : List (List Permutation) :=
  ws.foldr (fun w tail => (supportSplits w).flatMap fun head => tail.map (head ++ ·)) [[]]

abbrev Exponents := List ℕ
abbrev PolynomialTerm := Exponents × ℤ
abbrev Polynomial := List PolynomialTerm

def addTerm (p : Polynomial) (key : Exponents) (value : ℤ) : Polynomial :=
  match p with
  | [] => [(key, value)]
  | (k, v) :: rest => if k == key then (k, v + value) :: rest
      else (k, v) :: addTerm rest key value

/-- Divided difference `(f - sᵢf)/(xᵢ - xᵢ₊₁)`, in monomial coordinates. -/
def dividedDifference (p : Polynomial) (i : ℕ) : Polynomial :=
  p.foldl (fun output (e, c) =>
    let a := e[i]!
    let b := e[i+1]!
    let low := min a b
    let high := max a b
    (List.range (high - low)).foldl (fun out k =>
      let exponents := identity.map fun j =>
        if j == i then low + k else if j == i+1 then high - 1 - k else e[j]!
      addTerm out exponents (if a > b then c else -c)) output) []

def topExponents : Exponents := identity.reverse

def schubert : ℕ → Permutation → Polynomial
  | 0, _ => [(topExponents, 1)]
  | fuel+1, w => match (List.range 5).find? (fun i => !hasDescent w i) with
    | none => [(topExponents, 1)]
    | some i => dividedDifference (schubert fuel (swap w i (i+1))) i

/-- If a monomial has degree 15, the long divided difference is the
coefficient of `x₀⁵x₁⁴x₂³x₃²x₄` in its antisymmetrization. -/
def integrateMonomial (e : Exponents) : ℤ :=
  if e.mergeSort == identity then (if (15 - length e) % 2 = 0 then 1 else -1) else 0

def topProduct (u v w : Permutation) : ℤ :=
  (((schubert 15 u).flatMap fun (a, x) =>
    (schubert 15 v).flatMap fun (b, y) =>
      (schubert 15 w).map fun (c, z) =>
        x * y * z * integrateMonomial ((a.zipWith (· + ·) b).zipWith (· + ·) c))).sum

def u : Permutation := [0, 3, 2, 1, 5, 4]
def c : Permutation := [4, 0, 2, 5, 1, 3]

theorem main :
    length u + length u + length c = 15 ∧ topProduct u u c = 2 ∧
    ∀ ws : Triple, Relation.ReflTransGen (fun a b => b ∈ neighbors a) [u, u, c] ws →
      (∀ w ∈ ws, (supportIntervals w).length ≤ 2) ∧
      ∀ fs ∈ splittings ws, canBeTransverse fs = false := by sorry

end OMA.S_arxiv_2106_08716
