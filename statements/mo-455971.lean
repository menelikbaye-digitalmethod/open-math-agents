import Mathlib

/-!
# The Cauchy-Schwarz inequality behind a curvature ratio

The question studies the ratio `(∫ K² dA · A) / (∫ K dA)²` for triply periodic minimal surfaces; the
Cauchy-Schwarz inequality shows it is at least `1`. Formalized here: that inequality in its finite
form: `(∑ fᵢgᵢ)² ≤ (∑ fᵢ²)(∑ gᵢ²)` for real numbers.

Source: https://mathoverflow.net/questions/455971
-/

namespace OMA.S_mo_455971

theorem main : ∀ (n : ℕ) (f g : Fin n → ℝ), (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := by
  sorry

end OMA.S_mo_455971
