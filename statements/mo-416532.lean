import Mathlib

/-!
# Gauss circle problem for the square lattice

The question recalls the classical exact formula for the number of points of the square
lattice `ℤ²` in the closed disc of radius `r`:
`N(r) = 1 + 4 ⌊r⌋ + 4 Σ_{x=1}^{⌊r⌋} ⌊√(r² - x²)⌋`.

Formalized here: exactly this quoted formula for the square lattice, for every real `r ≥ 0`
(the number of `(x, y) ∈ ℤ²` with `x² + y² ≤ r²`). The question itself (an analogous exact
counting function for the honeycomb lattice) is NOT formalized.

Source: https://mathoverflow.net/questions/416532
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_416532

theorem main : ∀ r : ℝ, 0 ≤ r →
    (Set.ncard {p : ℤ × ℤ | (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ r ^ 2} : ℤ) =
      1 + 4 * (⌊r⌋₊ : ℤ) +
        4 * ∑ x ∈ Finset.Icc 1 ⌊r⌋₊, ⌊Real.sqrt (r ^ 2 - (x : ℝ) ^ 2)⌋ := by sorry

end OMA.S_mo_416532
