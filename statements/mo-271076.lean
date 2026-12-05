import Mathlib

/-!
# The closed form of the Catalan numbers

The question generalizes the Catalan numbers `Cₙ = (1/(n+1))·binom(2n, n)` to multi-indexed families.
Formalized here: that closed form for the Catalan numbers defined by their recursion: `Cₙ` equals
`binom(2n, n) / (n + 1)` (an exact division in `ℕ`).

Source: https://mathoverflow.net/questions/271076
-/

namespace OMA.S_mo_271076

theorem main : ∀ n : ℕ, catalan n = (2 * n).choose n / (n + 1) := by
  sorry

end OMA.S_mo_271076
