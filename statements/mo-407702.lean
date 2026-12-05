import Mathlib

/-!
# Turán-Nazarov's lemma for algebraic polynomials?

Source: https://mathoverflow.net/questions/407702 (Kamil K., 1 November 2021).

Nazarov-Turán's lemma states that for every `n`-term trigonometric polynomial `p`,
bounded interval `I ⊂ ℝ`, and measurable `E ⊆ I`,
`∫_I |p(t)|² dt ≤ (A * |I| / |E|)^{2(n - 1)} ∫_E |p(t)|² dt`.
The question asks whether a similar result holds for algebraic polynomials of degree `< n`
(in particular with exponent `2 * (n - 1)` or with a larger exponent).

We formalize both halves of the answer:
1. No with the trigonometric exponent `2 * (n - 1)`: for every `n ≥ 2` and every `A > 0`,
   the monomial `X ^ (n - 1)` on `[0, 1]` violates the inequality for a measurable subset
   `E ⊆ [0, 1]` of positive Lebesgue measure.
2. Yes with the sharp algebraic `L²` Remez exponent `2 * n - 1` (and universal constant `24`):
   for every `n ≥ 1`, every complex polynomial `P` of degree `< n`, every `a < b`, and every
   measurable set `E ⊆ [a, b]` of positive measure,
   `∫ t in Set.Icc a b, ‖P.eval (t : ℂ)‖ ^ 2 ≤ (24 * (b - a) / (volume E).toReal) ^ (2 * n - 1) * ∫ t in E, ‖P.eval (t : ℂ)‖ ^ 2`.
-/

namespace OMA.S_mo_407702

open MeasureTheory

/-- Answer to MathOverflow #407702: the `2 * (n - 1)` trigonometric exponent fails for every
`n ≥ 2` and `A > 0`, while the sharp algebraic `L²` Remez exponent `2 * n - 1` holds universally. -/
theorem main :
    (∀ (n : ℕ), 2 ≤ n → ∀ (A : ℝ), 0 < A →
      ∃ (E : Set ℝ), MeasurableSet E ∧ E ⊆ Set.Icc (0 : ℝ) 1 ∧
        0 < (volume E).toReal ∧
        ((A * 1 / (volume E).toReal) ^ (2 * (n - 1))) *
          ∫ t in E, ‖(Polynomial.X ^ (n - 1) : Polynomial ℂ).eval (t : ℂ)‖ ^ 2 <
          ∫ t in Set.Icc (0 : ℝ) 1,
            ‖(Polynomial.X ^ (n - 1) : Polynomial ℂ).eval (t : ℂ)‖ ^ 2) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (P : Polynomial ℂ), P.natDegree < n →
      ∀ (a b : ℝ), a < b → ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc a b →
        0 < (volume E).toReal →
        ∫ t in Set.Icc a b, ‖P.eval (t : ℂ)‖ ^ 2 ≤
          (24 * (b - a) / (volume E).toReal) ^ (2 * n - 1) *
            ∫ t in E, ‖P.eval (t : ℂ)‖ ^ 2) := by
  sorry

end OMA.S_mo_407702
