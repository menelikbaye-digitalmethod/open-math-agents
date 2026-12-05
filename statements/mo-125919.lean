import Mathlib

/-!
# Counting 0-1 matrices without null rows or columns

Source: https://mathoverflow.net/questions/125919 (asked by Jérôme JEAN-CHARLES)

Call `M(a₁, a₂)` the number of matrices with `a₁` rows and `a₂` columns, with entries `0` and
`1`, such that every line (row or column) contains at least one `1`. The first question asks how
to count them.

Formalization notes:
* A matrix is a function `Fin m → Fin n → Bool`, the entry `true` playing the role of `1`.
* We formalize only the first question (the two-dimensional case); the question about higher
  dimensional boxes is not addressed.
* The answer is the inclusion-exclusion formula over the set of columns forced to be null:
  `M(m, n) = ∑_{k=0}^{n} (-1)^k * C(n, k) * (2^(n-k) - 1)^m`.
-/

namespace OMA.S_mo_125919

open Finset

/-- The number of `m × n` matrices with entries in `Bool` having no null row and no null
column. -/
def count (m n : ℕ) : ℕ :=
  #({f : Fin m → Fin n → Bool | (∀ i, ∃ j, f i j = true) ∧ ∀ j, ∃ i, f i j = true} :
    Finset (Fin m → Fin n → Bool))

/-- The inclusion-exclusion formula for the number of 0-1 matrices without null lines. -/
theorem main : ∀ m n : ℕ, (count m n : ℤ) =
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℤ) * (2 ^ (n - k) - 1) ^ m := by
  sorry

end OMA.S_mo_125919
