import Mathlib

/-! # OEIS A165394

R. H. Hardin counts colourings of two rows of length n, with the lower row one
column to the right of the upper. The upper endpoints are 1 and 2 and the lower
endpoints are 3 and 4, in left-to-right order. Equal-colour cells must be
connected by side steps. Each cell has at most two horizontal neighbours and
one vertical neighbour, so the source's bound of three holds for every strip.
Zero denotes a missing cell. Widths below two contribute zero to the series.

Colin Barker conjectured the quartic and generating function in March 2018.
Source: https://oeis.org/A165394
-/

namespace OMA.S_oeis_a165394

namespace StripGeometry

abbrev Col := Nat × Nat

abbrev Cell := Nat × Bool

def AtColor (xs : List Col) (c : Nat) (p : Cell) : Prop :=
  ∃ v, xs[p.1]? = some v ∧ (if p.2 then v.2 else v.1) = c

/-- Side adjacency, with a harmless reflexive edge within each column. -/
def Touch (p q : Cell) : Prop :=
  p.1 = q.1 ∨ ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2)

inductive Walk (xs : List Col) (c : Nat) : Cell → Cell → Prop where
| stay {p} (hp : AtColor xs c p) : Walk xs c p p
| hop {p q} (hp : AtColor xs c p) (hq : AtColor xs c q) (ht : Touch p q) : Walk xs c p q
| join {p q r} (left : Walk xs c p q) (right : Walk xs c q r) : Walk xs c p r

def ConnectedColors (xs : List Col) : Prop :=
  ∀ c : Nat, c ≠ 0 → ∀ p q : Cell, AtColor xs c p → AtColor xs c q → Walk xs c p q

end StripGeometry

namespace SlantedArray

def colors : List Nat := [1, 2, 3, 4]

end SlantedArray

namespace StripCount

open StripGeometry SlantedArray

def alphabet : List (Nat × Nat) := colors.flatMap fun a => colors.map fun b => (a,b)

/-- All k-tuples of full physical columns, independent of any admissibility condition. -/
def fullWords : Nat → List (List Col)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun p => (fullWords k).map (p :: ·)

/-- Direct count in a duplicate-free enumeration of all colour choices. -/
noncomputable def filterCount {α : Type} (ws : List α) (P : α → Prop) : Nat := by
  classical
  exact (ws.filter (fun w => decide (P w))).length

def lastTop (a : Nat) : List Col → Nat
  | [] => a
  | p :: xs => lastTop p.1 xs

/-- Test a geometric predicate on every strip. Specifying the four corner colours
leaves the first upper colour and the remaining n−2 full columns to enumerate.
The rightmost full column's upper entry must have colour 2. -/
noncomputable def physicalCount (n : Nat) (P : List Col → Prop) : Nat :=
  if n < 2 then 0 else
    (colors.map (fun a => filterCount (fullWords (n-2)) (fun xs =>
      lastTop a xs = 2 ∧ P ((1,0) :: (a,3) :: (xs ++ [(0,4)]))))).sum

end StripCount

namespace FourColorStrip

/-- Number of corner-anchored colourings of the slanted strip for which each
colour is connected by a walk along cell sides. Widths below two count as zero. -/
noncomputable def boardCount (n : Nat) : Nat :=
  StripCount.physicalCount n StripGeometry.ConnectedColors

end FourColorStrip

open FourColorStrip PowerSeries

theorem main :
    (∀ n : ℕ, 2 ≤ n → 3 * boardCount n + 20*n + 4*n^3 = 15 + 11*n^2 + n^4) ∧
    (PowerSeries.mk (fun n => (boardCount n : ℤ))) * (1 - X)^5 =
      X^2 * (1 + X) * (1 + 3*X - X^2 + X^3) := by
  sorry

end OMA.S_oeis_a165394
