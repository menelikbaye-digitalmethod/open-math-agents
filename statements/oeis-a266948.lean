import Mathlib

/-!
# A266948: least prime `p` such that `p-2` and `6n-p` are also prime

Source: https://oeis.org/A266948
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A266948(n) (offset 0) is the least prime `p` such that `p-2` and `6n-p` are also prime, or 0
if no such prime exists: 0, 0, 5, 5, 5, 7, 5, 5, 5, 7, 7, 5, ... The existence of `a(n)`
corresponds to a Goldbach decomposition `6n = p + (6n-p)` using the upper member `p` of a twin
prime pair.

Conjecture (OEIS comments): `a(n) > 0` for all `n > 1`. (The entry derives this from a
conjecture of Zwillinger, 1978, and presents the slow growth of the record values as strong
evidence for it.)

Formalization notes:
* With `q = p - 2` and `r = 6n - p`, the statement asks for primes `q`, `q + 2` and `r` with
  `q + 2 + r = 6n`; this avoids subtraction in the natural numbers.
* Zwillinger's stronger conjecture (for `n > 701`, with further conditions on `6n+2`) is not
  stated here.
-/

namespace OMA.S_oeis_a266948

/-- For every `n > 1` there are primes `q`, `q + 2`, `r` with `(q + 2) + r = 6n`. -/
theorem main :
    ∀ n : ℕ, 1 < n → ∃ q r : ℕ, q.Prime ∧ (q + 2).Prime ∧ r.Prime ∧ q + 2 + r = 6 * n := by
  sorry

end OMA.S_oeis_a266948
