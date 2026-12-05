import Mathlib

/-!
# A322108: Lengths of alternating rectangular spiral iterations

Source: https://oeis.org/A322108
Credit: Drew Edgette (sequence), Colin Barker (conjecture)
Text credit: OEIS Foundation, CC BY-SA 4.0.

Iteration j has j steps. Every step extends exactly one side of the bounding
rectangle by a unit. The turning direction reverses at the start of a new
iteration. Its first step extends the current side from its boundary by one
unit; each later step crosses an axis of the current rectangle and extends it.
Because the axes alternate, the new width or height at step i (starting at 1)
is (i + 1) / 2 rounded down.

The correction is 2 minus the sum of the nth powers of the two complex square
roots of -1. The conjecture is written after multiplication by eight.
-/

namespace OMA.S_oeis_a322108

def steps (n : ℕ) : ℕ := n * (n + 1) / 2

def cumulative (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i + 2) / 2

def distance (n : ℕ) : ℤ :=
  (cumulative (steps n) : ℤ) - cumulative (steps (n - 1) + 1) + 1

def correction (n : ℕ) : ℤ :=
  if n % 4 = 0 then 0 else if n % 4 = 2 then 4 else 2

theorem main : ∀ n : ℕ, 1 ≤ n →
    8 * distance n = correction n + 6 * (n : ℤ) - 2 * (n : ℤ)^2 + 2 * (n : ℤ)^3 := by sorry

end OMA.S_oeis_a322108
