import Mathlib

/-!
# The closed form of 1 + w + ⋯ + w^(n-1)

The question asks for the functional inverse of `z = 1 + w + ⋯ + w^(n-1)`. Formalized here: the closed
form that relation rests on: `(1 + w + ⋯ + w^(n-1))(w - 1) = wⁿ - 1` for every complex `w`.

Source: https://mathoverflow.net/questions/415854
-/

namespace OMA.S_mo_415854

theorem main : ∀ (n : ℕ) (w : ℂ), (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = w ^ n - 1 := by
  sorry

end OMA.S_mo_415854
