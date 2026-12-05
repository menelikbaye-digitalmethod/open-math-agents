import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A343755 — all regions formed by extended equilateral-triangle chords

Source: https://oeis.org/A343755
Credit: @ATLAS33137
Conjecture: Scott R. Shannon, OEIS A343755, CC BY-SA 4.0.

The boundary points include the corners. The lines are full lines through
distinct points, including the three sides. A343755 counts all connected
regions of the complement and A344279 counts the bounded ones.

The source's shifted A121205 identity is printed for n ≥ 7. That range
uses the polynomial extension of the digit-value rule for 666. A121205
itself starts at base 7, so the literal sequence identity applies from
n = 8. At n = 7 the polynomial value is 258, while 666 is invalid in base 6.
-/

namespace OMA.S_oeis_a343755

abbrev Point := ℝ × ℝ

/-- The affine image of the equilateral triangle with corner coordinates
(0,0), (n,0), and (0,n). An invertible affine map preserves bounded regions. -/
def boundaryPoints (n : ℕ) : Set Point :=
  {p | ∃ i : Fin (n + 1),
    p = ((i.val : ℝ), 0) ∨ p = (0, (i.val : ℝ)) ∨
      p = ((i.val : ℝ), (n : ℝ) - (i.val : ℝ))}

def fullLine (p q : Point) : Set Point :=
  {x | (q.1 - p.1) * (x.2 - p.2) = (q.2 - p.2) * (x.1 - p.1)}

def complementOfLines (n : ℕ) : Set Point :=
  {x | ¬ ∃ p ∈ boundaryPoints n, ∃ q ∈ boundaryPoints n, p ≠ q ∧ x ∈ fullLine p q}

def regions (n : ℕ) : Set (Set Point) :=
  {C | ∃ x ∈ complementOfLines n, C = connectedComponentIn (complementOfLines n) x}

noncomputable def totalRegions (n : ℕ) : ℕ := (regions n).ncard

noncomputable def boundedRegions (n : ℕ) : ℕ :=
  {C | C ∈ regions n ∧ Bornology.IsBounded C}.ncard

/-- Polynomial extension of the value of the digits 666 in base b. -/
def baseValue666 (b : ℕ) : ℕ := 6 * (b ^ 2 + b + 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      totalRegions n = boundedRegions n + 6 * (n ^ 2 + 1 - n)) ∧
    (∀ n : ℕ, 7 ≤ n →
      totalRegions n = boundedRegions n + baseValue666 (n - 1)) := by
  sorry

end OMA.S_oeis_a343755
