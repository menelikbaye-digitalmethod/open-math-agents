import Mathlib

/-!
# A134876: Number of Proth primes 1 + k*2^n with k odd and k < 2^n

Source: https://oeis.org/A134876
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`a(n)` (offset 1) is the number of primes of the form `1 + k*2^n` with `k` odd and `k < 2^n`;
the sequence starts 1, 2, 1, 3, 4, 8, 18, 23, 44, 73, ... (e.g. `a(2) = 2` from 5 and 13).

Conjecture (Thomas Ordowski, Oct 17 2014): `a(n) ~ C * 2^n / n`, where `C = 1/(2 log 2)`.

Formalization note: `~` is asymptotic equivalence as `n → ∞`
(`Asymptotics.IsEquivalent` along `Filter.atTop`); `log` is the natural logarithm.
-/

namespace OMA.S_oeis_a134876

/-- A134876(n): the number of odd `k < 2^n` such that `1 + k * 2^n` is prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 ^ n)).filter (fun k : ℕ => Odd k ∧ (1 + k * 2 ^ n).Prime)).card

/-- Ordowski's conjecture: `a(n) ~ 2^n / (2 log 2 * n)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 1 / (2 * Real.log 2) * (2 : ℝ) ^ n / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a134876
