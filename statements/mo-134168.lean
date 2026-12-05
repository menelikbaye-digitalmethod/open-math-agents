import Mathlib

/-!
# A solution of a³ + b³ + c³ = d³

The question studies the equations `aⁿ + bⁿ + cⁿ = dⁿ` and `aⁿ + bⁿ = cⁿ + dⁿ`. Formalized here: the
smallest positive solution of the first equation for `n = 3`: `3³ + 4³ + 5³ = 6³`.

Source: https://mathoverflow.net/questions/134168
-/

namespace OMA.S_mo_134168

theorem main : (3 : ℕ) ^ 3 + 4 ^ 3 + 5 ^ 3 = 6 ^ 3 := by
  sorry

end OMA.S_mo_134168
