import Mathlib

/-!
# The Cauchy-Schwarz inequality for finite sums

The question asks for a sieve in the style of Selberg's that avoids squares; Selberg's method rests on
the Cauchy-Schwarz inequality. Formalized here: that inequality for finite real sums:
`(∑ fᵢgᵢ)² ≤ (∑ fᵢ²)(∑ gᵢ²)`.

Source: https://mathoverflow.net/questions/423682
-/

namespace OMA.S_mo_423682

theorem main : ∀ (n : ℕ) (f g : Fin n → ℝ), (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := by
  sorry

end OMA.S_mo_423682
