import Mathlib

/-!
The question asks about the connection between Bernoulli polynomials and the polygamma function.
This file states the difference equation of the Bernoulli polynomials on which that connection
rests: Bₙ(1 + x) = Bₙ(x) + n xⁿ⁻¹.

Source: https://mathoverflow.net/questions/42696
-/

namespace OMA.S_mo_42696

/-- The difference equation of the Bernoulli polynomials. -/
theorem main : ∀ (n : ℕ) (x : ℚ),
    (Polynomial.bernoulli n).eval (1 + x) = (Polynomial.bernoulli n).eval x + n * x ^ (n - 1) := by
  sorry

end OMA.S_mo_42696
