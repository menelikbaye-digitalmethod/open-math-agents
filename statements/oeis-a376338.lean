import Mathlib

/-!
# OEIS A376338: `φ(k)/2 - 1 = φ(k+1)`

Source: https://oeis.org/A376338
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `k` such that `φ(k)/2 - 1 = φ(k + 1)`, where `φ` is Euler's
totient (offset 1: `11, 19, 43, 49, 67, 163, 211, …`; e.g. `φ(49)/2 - 1 = 20 = φ(50)`). The
entry states the conjecture: this sequence is the union of `{49}` and the primes of the form
`4p - 1` where `p` is an odd prime.

Conventions:
* Numbers are positive integers `k ≥ 1`; the equation is read in `ℚ` (so `φ(k)/2` is exact
  division and `- 1` is not truncated).
* The primes of the form `4p - 1` with `p` an odd prime are the primes `q` with `q = 4p - 1` for
  some prime `p ≠ 2`.
-/

namespace OMA.S_oeis_a376338

/-- `k ≥ 1` with `φ(k)/2 - 1 = φ(k + 1)`. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ (k.totient : ℚ) / 2 - 1 = (k + 1).totient

/-- The conjecture stated in the entry: the terms are `49` and the primes `4p - 1`, `p` an odd
prime. -/
theorem main : {k : ℕ | IsTerm k} =
    {49} ∪ {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ q = 4 * p - 1} := by
  sorry

end OMA.S_oeis_a376338
