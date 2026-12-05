import Mathlib

/-!
# The composite Egyptian unity sum set of the question

The question calls a set of distinct positive integers whose reciprocals sum to `1` an Egyptian unity sum
set, and composite when every element is composite; it gives `{4, 6, 8, 9, 10, 12, 15, 18, 24}` as an
example for `n = 9`. Formalized here: that example: its reciprocals sum to `1` and every element is
composite (greater than `1` and not prime).

Source: https://mathoverflow.net/questions/467642
-/

namespace OMA.S_mo_467642

theorem main : (∑ c ∈ ({4, 6, 8, 9, 10, 12, 15, 18, 24} : Finset ℕ), (1 : ℚ) / c) = 1 ∧ ∀ c ∈ ({4, 6, 8, 9, 10, 12, 15, 18, 24} : Finset ℕ), 1 < c ∧ ¬ c.Prime := by
  sorry

end OMA.S_mo_467642
