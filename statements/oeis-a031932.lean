import Mathlib

/-!
# OEIS A031932: lower primes of consecutive primes differing by 14

Source: https://oeis.org/A031932
`a(n)` is the lower prime of the `n`-th pair of consecutive primes having a difference of 14
(offset 1, terms 113, 293, 317, 773, 839, 863, 953, 1409, ...).
Conjecture (Jahangeer Kholdi and Farideh Firoozbakht, Nov 29 2014): the sequence is infinite and
for every `n`, `a(n+1) < a(n)^(1+1/n)`; i.e., `a(n)^(1/n)` is a strictly decreasing function of `n`.

Conventions. `p` is a term when `p` and `p + 14` are prime and no number strictly between them is
prime. With offset 1, `a(n) = Nat.nth IsTerm (n - 1)`, so `a(n+1)` is `Nat.nth IsTerm n`; "for
every `n`" is every `n ≥ 1`. The exponent `1 + 1/n` is real, so the inequality is stated in `ℝ`
(real power). The two parts are stated as a conjunction. This is the same encoding as the merged
`oeis-a031930` (difference 12). The definition reproduces the 40 listed terms.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a031932

/-- `p` and `p + 14` are consecutive primes. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ (p + 14).Prime ∧ ∀ q, p < q → q < p + 14 → ¬ q.Prime

theorem main :
    {p : ℕ | IsTerm p}.Infinite ∧
      ∀ n : ℕ, 1 ≤ n →
        (Nat.nth IsTerm n : ℝ) < (Nat.nth IsTerm (n - 1) : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a031932
