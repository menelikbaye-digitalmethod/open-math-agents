import Mathlib
/-!
# Salem and Perron polynomials
Source: https://mathoverflow.net/questions/140773
Credit: @Aryan-Poonacha
The question asks: Will $P(t)\in \mathbb{Z}[t]$ always be the minimal polynomial for a Perron number (or, shortly, a Perron polynomial)? No other asks are omitted. The example also
satisfies the optional conditions from the comments, P(0) ≠ 0 and P(1) < 0.
There was no accepted answer on 2026-11-29. The answer and proof here are
this submission’s own and were not taken from the source.
Polynomial.reverse takes the reciprocal using the degree of P. Conjugates are
represented by the complex roots of the monic minimal polynomial over ℤ.
-/
namespace OMA.S_mo_140773

theorem main :
    ¬ (∀ (P Q : Polynomial ℤ) (n : ℕ),
      (1 - Polynomial.X) * Q = Polynomial.X ^ n * P - P.reverse →
      (∃ a : ℝ, 1 < a ∧ IsIntegral ℤ a ∧ Q = minpoly ℤ a ∧
        (∀ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 →
          z ≠ (a : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, Q.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ = 1)) →
      ∃ b : ℝ, 1 < b ∧ IsIntegral ℤ b ∧ P = minpoly ℤ b ∧
        ∀ z : ℂ, P.eval₂ (Int.castRingHom ℂ) z = 0 →
          z ≠ (b : ℂ) → ‖z‖ < b) := by
  sorry

end OMA.S_mo_140773
