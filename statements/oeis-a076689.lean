import Mathlib

/-!
# OEIS A076689: Smallest k such that k*prime(n)# + 1 is prime where prime(n)# is the n-th primorial number A002110(n).

Source: https://oeis.org/A076689
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

From Pierre CAMI, Sep 12 2017: Conjectures: lim{N->infinity} (Sum{n=1..N} a(n)) / (Sum_{n=1..N} n) = 1/2; a(n)/n is always < 4. This is certified for the first 3100 primes a(n)*prime(n)#+1.
-/

namespace OMA.S_oeis_a076689

/-- The `n`-th primorial number, product of the first `n` primes. -/
noncomputable def primorial (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, Nat.nth Nat.Prime k

/-- Smallest positive `k` such that `k * prime(n)# + 1` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.Prime (k * primorial n + 1)}

/-- Conjecture: `(∑_{n=1..N} a(n)) / (∑_{n=1..N} n) → 1/2` as `N → ∞`, and `a(n) < 4*n` for all `n ≥ 1`. -/
theorem main :
    Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / (∑ n ∈ Finset.Icc 1 N, (n : ℝ)))
        Filter.atTop
        (nhds (1 / 2 : ℝ)) ∧
      (∀ n : ℕ, 0 < n → a n < 4 * n) := by sorry

end OMA.S_oeis_a076689
