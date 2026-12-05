import Mathlib

/-!
The question asks about the reflection formula for the Hurwitz zeta function and odd zeta values.
This file states the classical evaluation the reflection formula gives at the negative integers:
ζ(−k) = −B'_{k+1} / (k + 1), where B' are the Bernoulli numbers with B'₁ = +1/2.

Source: https://mathoverflow.net/questions/265384
-/

namespace OMA.S_mo_265384

/-- Values of the Riemann zeta function at the non-positive integers. -/
theorem main : ∀ k : ℕ, riemannZeta (-k) = -bernoulli' (k + 1) / (k + 1) := by
  sorry

end OMA.S_mo_265384
