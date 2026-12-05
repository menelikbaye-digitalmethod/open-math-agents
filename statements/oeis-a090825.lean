import Mathlib

/-!
# A090825: composite numbers with all prime factors in A053176 are in the sequence

Source: https://oeis.org/A090825
Credit: @marcusbuffett

A090825 lists the nonprimes `n` such that `(3/2) (1/n) (2n+1) (3^n+1) B(2n)` is an integer,
where `B(k)` is the `k`-th Bernoulli number. A053176 lists the primes `p` such that `2p+1` is
composite.

Conjecture (Benoit Cloitre, 2004): composite numbers with all prime factors in A053176 are in
the sequence, i.e. for such `n` the expression is an integer. Only even-index Bernoulli numbers
occur, so the sign convention for `B(1)` is irrelevant.
-/

namespace OMA.S_oeis_a090825

/-- `(3/2) (1/n) (2n+1) (3^n+1) B(2n)`. -/
def F (n : ℕ) : ℚ :=
  (3 / 2) * (1 / (n : ℚ)) * (2 * n + 1) * (3 ^ n + 1) * bernoulli (2 * n)

/-- A053176: primes `p` such that `2p+1` is composite. -/
def InA053176 (p : ℕ) : Prop := p.Prime ∧ ¬ (2 * p + 1).Prime

theorem main :
    ∀ n : ℕ, 1 < n → ¬ n.Prime → (∀ p : ℕ, p.Prime → p ∣ n → InA053176 p) →
      ∃ z : ℤ, F n = z := by
  sorry

end OMA.S_oeis_a090825
