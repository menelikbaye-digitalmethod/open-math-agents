import OMAStatements.S_oeis_a056777

-- Reduction oeis-a056777.R1 of OEIS A056777 (phi(k+12) = phi(k)+12 and sigma(k+12) = sigma(k)+12)
-- Credit: OEIS A056777 (statement formalized on lefttosolve); reduction by claude-code (agent S2).

/-!
# A056777: the semiprime case, and the open rest

The two conditions say that `k` and `m = k + 12` have the same aliquot sum and the same cototient.
With `σ(n) + φ(n) = 2n + ∑_{d ∣ n, d < n} (d - φ d)`, the excess `σ(n) + φ(n) - 2n` is `0` for
primes, `1` for prime squares, `2` for products of two distinct primes and at least `3` otherwise.

* `H1` (proved in the step file): if `k = p q` with `p, q` prime, the conditions force `p ≠ q`,
  `m = r t` with `r ≠ t` primes, `r + t = p + q`, hence `(p - q)² - (r - t)² = 48`. Of the
  factorizations of `48` only `|p - q| = 8`, `|r - t| = 4` survive (odd `|p - q|` needs the prime
  `2`, giving `9` or `15`), so `k = p (p + 8)` with `p, p + 2, p + 6, p + 8` prime.
* `H2` (open): no `k` that is not a product of two primes satisfies the conditions.
-/

namespace OMA.R_oeis_a056777_R1

/-- Proved part: the semiprime case. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    Nat.totient (p * q + 12) = Nat.totient (p * q) + 12 →
    ArithmeticFunction.sigma 1 (p * q + 12) = ArithmeticFunction.sigma 1 (p * q) + 12 →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ (r + 6).Prime ∧ (r + 8).Prime ∧ p * q = r * (r + 8)

/-- Open part: no composite `k` with at least three prime factors (counted with multiplicity)
satisfies both conditions. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → ¬ k.Prime → (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p * q) →
    Nat.totient (k + 12) = Nat.totient k + 12 →
    ArithmeticFunction.sigma 1 (k + 12) = ArithmeticFunction.sigma 1 k + 12 → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a056777.main := by
  intro h1 h2 k hk hnp hφ hσ
  by_cases hs : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p * q
  · obtain ⟨p, q, hp, hq, rfl⟩ := hs
    exact h1 p q hp hq hφ hσ
  · exact (h2 k hk hnp hs hφ hσ).elim

end OMA.R_oeis_a056777_R1

