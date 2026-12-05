import Mathlib

/-! # Elementary extension of Bernoulli polynomials to real orders
Source: https://mathoverflow.net/questions/99979

We ask for an extension to all real orders agreeing with every ordinary
Bernoulli polynomial. We require each section to be a polynomial in the
argument, a stronger sufficient condition than being elementary.
No recurrence or differential equation in the order is imposed.
-/
namespace OMA.S_mo_99979

theorem main :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ (n : ℕ) (x : ℝ), B (n : ℝ) x =
        ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x) ∧
      (∀ s : ℝ, ∃ p : Polynomial ℝ, ∀ x : ℝ, B s x = p.eval x) := by
  sorry

end OMA.S_mo_99979
