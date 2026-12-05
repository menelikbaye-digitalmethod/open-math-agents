import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fastest sine of a large power of 2

Source: https://mathoverflow.net/questions/415333
Credit: @yhay81

The question asks for the fastest known way to compute `sin(2^n)` for large `n`. A comment
suggests double angle identities: with `s_n = sin(2^n)`,
`s_n = 2 s_(n-1) (1 - 2 s_(n-2)²)`.

Stated here is that recurrence, in the form `s (n + 2) = 2 s (n + 1) (1 - 2 (s n)²)` for every
`n : ℕ`, with `s n = sin(2^n)` (real sine).

Not stated here: the question itself (fast algorithms, lower bounds on the running time) and
the error analysis that such a recurrence would need.
-/

namespace OMA.S_mo_415333

theorem main :
    ∀ n : ℕ, Real.sin ((2 : ℝ) ^ (n + 2)) =
      2 * Real.sin ((2 : ℝ) ^ (n + 1)) * (1 - 2 * Real.sin ((2 : ℝ) ^ n) ^ 2) := by
  sorry

end OMA.S_mo_415333
