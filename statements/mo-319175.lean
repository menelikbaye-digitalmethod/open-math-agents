import Mathlib

/-!
# Gaussian square-free moat

Source: https://mathoverflow.net/questions/319175

Credit: @max-otc

Claim: there is a sequence of pairwise distinct square-free Gaussian integers whose consecutive differences are bounded in absolute value. The question has no stated expectation, so it is stated as asked (existence).
Conventions: Gaussian integers are `GaussianInt` = `ℤ[i]`, and square-free is Mathlib's `Squarefree` (units count as square-free, 0 does not). The sequence is indexed from 0 instead of 1, which changes nothing. Boundedness of `|z_{n+1} - z_n|` is stated as boundedness of its squared modulus `re^2 + im^2` by some natural number `C`, which is equivalent.
-/

namespace OMA.S_mo_319175

/-- Squared modulus of a Gaussian integer, `re^2 + im^2`. -/
def sqMod (w : GaussianInt) : ℤ := w.re ^ 2 + w.im ^ 2

/-- There is an injective sequence of square-free Gaussian integers with bounded steps. -/
theorem main : ∃ z : ℕ → GaussianInt, Function.Injective z ∧ (∀ n, Squarefree (z n)) ∧
    ∃ C : ℕ, ∀ n, sqMod (z (n + 1) - z n) ≤ (C : ℤ) := by
  sorry

end OMA.S_mo_319175
