import Mathlib

/-!
# OEIS A286758: sigma(k) divides sigma(k!); a conjecture on Fermat primes

Source: https://oeis.org/A286758
Credit: Sudharsan Rajendiran

A286758 lists the numbers `k` such that `sigma(k)` divides `sigma(k!)`. The entry conjectures:
if `p` is a Fermat prime `> 3` (A019434), then both `sigma((p-1)!) mod sigma(p-1)` and
`sigma(T(p-1)) mod sigma(p-1)` are not 0, where `T(n) = n(n+1)/2` is the `n`-th triangular number.
In particular `p - 1` is then not in A286758. We state the conjecture.

Conventions: `sigma n = Sum_{d | n} d`. A Fermat prime is a prime of the form `2^(2^k) + 1`.
Being nonzero modulo is stated as non-divisibility. (For the known Fermat primes 5, 17, 257, 65537 the
residues are `4, 4`; `7, 22`; `91, 382`; `75405, 98302`.)
-/

namespace OMA.S_oeis_a286758

/-- The sum of divisors `sigma n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem main : ∀ p : ℕ, p.Prime → (∃ k : ℕ, p = 2 ^ (2 ^ k) + 1) → 3 < p →
    ¬ sigma (p - 1) ∣ sigma (p - 1).factorial ∧
    ¬ sigma (p - 1) ∣ sigma ((p - 1) * p / 2) := by
  sorry

end OMA.S_oeis_a286758
