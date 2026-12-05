import Mathlib

/-!
# A275113: enclosing a polyomino with a one-cell gap

Source: https://oeis.org/A275113 (Charlie Neder's comment, July 11, 2018).
Reference sequence: https://oeis.org/A261491.
Neighborhood convention: https://oeis.org/A275113/a275113_1.py.txt.
Credit: @hristovassilev

The house is an edge-connected polyomino. For the ordinary wall we count
its external edge-neighbors. For the gapped wall we first reserve all
edge- and corner-neighbors of the house and then count the external
edge-neighbors of the resulting region, as in the OEIS program.
-/

namespace OMA.S_oeis_a275113

abbrev Cell := ℤ × ℤ

def edgeSteps : Finset Cell := {(1, 0), (-1, 0), (0, 1), (0, -1)}

def bufferSteps : Finset Cell :=
  {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)}

def expand (s steps : Finset Cell) : Finset Cell :=
  s.biUnion fun p => steps.image fun d => (p.1 + d.1, p.2 + d.2)

/-- Every two cells of the house are joined by edge steps inside it. -/
def Connected (s : Finset Cell) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s,
    Relation.ReflTransGen (fun x y : Cell =>
      x ∈ s ∧ y ∈ s ∧ (y.1 - x.1, y.2 - x.2) ∈ edgeSteps) a b

def sitePerimeter (s : Finset Cell) : ℕ := (expand s edgeSteps \ s).card

/-- All wall sizes attained by houses of exactly n cells, with or without a gap. -/
def wallSizes (gap : Bool) (n : ℕ) : Set ℕ :=
  {w | ∃ s : Finset Cell, Connected s ∧ s.card = n ∧
    sitePerimeter (if gap then expand s bufferSteps else s) = w}

/-- On positive inputs this is 2 + ceil(sqrt(8*n - 4)), the value A261491(n). -/
def a261491 (n : ℕ) : ℕ := 3 + Nat.sqrt (8 * n - 5)

/-- Neder's implication. Each least-element claim includes attainment. -/
theorem main :
    (∀ n : ℕ, 0 < n → IsLeast (wallSizes false n) (a261491 n)) →
    ∀ n : ℕ, 0 < n → IsLeast (wallSizes true n) (a261491 n + 8) := by
  sorry

end OMA.S_oeis_a275113
