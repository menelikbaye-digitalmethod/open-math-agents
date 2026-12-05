import Mathlib

/-!
# Uniform cancellation in a reciprocal prime sum

Source: https://mathoverflow.net/questions/247958
Question by pqpq, August 21, 2016 (CC BY-SA 3.0).
Formalization credit: @momiji555

The sum runs over primes p with exp((log x)^(3/4)) <= p <= x and has
summand 1 / p^(1 + i*t). Both x and t are real, and log is the natural
logarithm. Complex powers use Mathlib's principal complex power; their
bases here are positive primes, so there is no branch ambiguity.

The range 1 <= t <= x is read uniformly: the threshold in x may depend
on epsilon, but not on t. The epsilon formulation below states exactly
that the modulus of the sum is o(log(log x)) on that range as x tends
to positive infinity. Requiring the threshold to be at least 3 only
keeps log(log x) positive and does not change the asymptotic assertion.
-/

namespace OMA.S_mo_247958

open scoped BigOperators

/-- The finite prime sum, retaining both endpoints of the source's window. -/
noncomputable def primeSum (x t : ℝ) : ℂ := by
  classical
  exact ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((Real.log x) ^ ((3 : ℝ) / 4)) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ x),
    1 / (p : ℂ) ^ ((1 : ℂ) + Complex.I * (t : ℂ))

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧
      ∀ x t : ℝ, X ≤ x → 1 ≤ t → t ≤ x →
        ‖primeSum x t‖ ≤ ε * Real.log (Real.log x) := by
  sorry

end OMA.S_mo_247958