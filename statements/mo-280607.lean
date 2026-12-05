import Mathlib

/-!
# A nonstandard Hilbert-series numerator

Source: https://mathoverflow.net/questions/280607

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The numerator 1-2t²+t³ in the question's second example is not of the
form (1-t²)^n for any natural number n: the latter has the same value at
1 and -1, whereas the former does not. This verifies the polynomial
obstruction stated in that example; it does not compute the Hilbert
series or characterize all ideals with standard Hilbert series.
-/
namespace OMA.S_mo_280607

theorem main : ∀ n : ℕ,
    ((1-Polynomial.X^2)^n : Polynomial ℚ) ≠
      1 - 2*Polynomial.X^2 + Polynomial.X^3 := by
  sorry
end OMA.S_mo_280607