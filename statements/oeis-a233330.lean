import Mathlib

/-!
# The column recurrence for OEIS A233330

Source: https://oeis.org/A233330
Credit: @darylmartis

Jeffery describes a candidate core by four ordered edge choices, each in
`1, …, n − 1`. His four nonnegative gaps test whether it is a core.
The indices below are shifted down by one, which preserves every gap.
The ordered choices count distinct placements as in A233330.
-/

namespace OMA.S_oeis_a233330

/-- Number of cores around the rhombus with acute angle kπ/n, including
the square when 2k = n. The tests are the four gaps in the OEIS algorithm. -/
def T (n k : ℕ) : ℕ :=
  ∑ a : Fin (n - 1), ∑ b : Fin (n - 1), ∑ c : Fin (n - 1), ∑ d : Fin (n - 1),
    if a.val ≤ d.val + k ∧ b.val ≤ a.val + (n - k) ∧
       c.val ≤ b.val + k ∧ d.val ≤ c.val + (n - k) then 1 else 0

/-- Each column has vanishing fifth forward difference, starting at its
first defined row. Its initial values are supplied by the core count. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
    ∑ h ∈ Finset.range 6,
      (-1 : ℤ) ^ h * (Nat.choose 5 h : ℤ) * (T (n + 5 - h) k : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a233330
