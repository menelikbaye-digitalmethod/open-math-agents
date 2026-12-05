import Mathlib

/-!
# OEIS A194701 and A194271

OEIS A194701 conjectures that the stage counts for the third-kind and second-kind
D-toothpick rules have infinitely many distinct values in common.

Sources: https://oeis.org/A194701, https://oeis.org/A194700,
https://oeis.org/A194271, https://oeis.org/A194270, and https://oeis.org/A220500.
The midpoint convention for the third kind follows the diagonal-shortening rule
described in the program linked from A220500. Coordinates are scaled by two.
-/

namespace OMA.S_oeis_a194701

abbrev Point := ℤ × ℤ
abbrev Segment := Point × Point

def segment (a b : Point) : Segment :=
  if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then (a, b) else (b, a)

def turn (a b c : Point) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def inInterior (p : Point) (e : Segment) : Bool :=
  let (a, b) := e
  decide (p ≠ a ∧ p ≠ b ∧ turn a b p = 0 ∧
    min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2)

/-- A crossing in the interior of both segments. -/
def crosses (e f : Segment) : Bool :=
  decide (turn e.1 e.2 f.1 * turn e.1 e.2 f.2 < 0 ∧
    turn f.1 f.2 e.1 * turn f.1 f.2 e.2 < 0)

def clashes (e f : Segment) : Bool :=
  e == f || crosses e f || inInterior e.1 f || inInterior e.2 f ||
    inInterior f.1 e || inInterior f.2 e

/-- The two directions at 135 degrees to the segment pointing back from the exposed endpoint. -/
def branchDirections (x y : ℤ) : Finset Point :=
  if x = 0 then {(1, y), (-1, y)}
  else if y = 0 then {(x, 1), (x, -1)}
  else {(x, 0), (0, y)}

def extend (p d : Point) (length : ℤ) : Point :=
  (p.1 + length * d.1, p.2 + length * d.2)

def neighbors (old : Finset Segment) (p : Point) : Finset Point :=
  (old.filter fun e => e.1 = p ∨ e.2 = p).image fun e =>
    if e.1 = p then e.2 else e.1

/-- Each proposal records a starting point and a direction. -/
def proposals (old : Finset Segment) : Finset (Point × Point) :=
  (old.biUnion fun e => {e.1, e.2}).biUnion fun p =>
    let ns := neighbors old p
    if ns.card = 1 then
      ns.biUnion fun q =>
        (branchDirections (Int.sign (p.1 - q.1)) (Int.sign (p.2 - q.2))).image (p, ·)
    else ∅

def fullSegment (proposal : Point × Point) : Segment :=
  segment proposal.1 (extend proposal.1 proposal.2 2)

def withoutMutualClashes (candidates : Finset Segment) : Finset Segment :=
  candidates.filter fun e => ∀ f ∈ candidates, f ≠ e → clashes e f = false

/-- A stopped half-diagonal may end at a segment's midpoint. Its interior must stay clear. -/
def shortFits (start tip : Point) (old : Segment) : Bool :=
  let e := segment start tip
  !(e == old || crosses e old || inInterior start old ||
    inInterior old.1 e || inInterior old.2 e)

def added (thirdKind : Bool) (old : Finset Segment) : Finset Segment :=
  let moves := proposals old
  let free := (moves.image fullSegment).filter fun e => ∀ f ∈ old, clashes e f = false
  let full := withoutMutualClashes free
  if thirdKind then
    let half := (moves.filter fun (p, d) =>
      let tip := extend p d 1
      d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ fullSegment (p, d) ∉ full ∧
        ∀ f ∈ old ∪ full, shortFits p tip f = true).image fun (p, d) =>
          segment p (extend p d 1)
    full ∪ withoutMutualClashes half
  else full

def pattern (thirdKind : Bool) : ℕ → Finset Segment
  | 0 => ∅
  | 1 => {segment (0, 0) (2, 2)}
  | n + 2 =>
    let old := pattern thirdKind (n + 1)
    old ∪ added thirdKind old

def count (thirdKind : Bool) (n : ℕ) : ℕ :=
  (pattern thirdKind n).card - (pattern thirdKind (n - 1)).card

theorem main : (Set.range (count true) ∩ Set.range (count false)).Infinite := by
  sorry

end OMA.S_oeis_a194701
