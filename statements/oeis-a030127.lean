import Mathlib

/-!
# OEIS A030127: where the n-Somos sequence first becomes nonintegral

Source: https://oeis.org/A030127
For `n ≥ 8`, `a(n)` is the term at which the `n`-Somos sequence first becomes nonintegral. The
`n`-Somos sequence (as written out in A101591) is `S(0) = S(1) = ... = S(n-1) = 1` and
`S(m) = (∑_{j=1}^{⌊n/2⌋} S(m-j) S(m-n+j)) / S(m-n)` for `m ≥ n`. Offset 8, terms
17, 19, 20, 22, 24, 27, 28, 30, 33, ... A101591 is defined as the positions of the odd terms of
A030127 (the `n ≥ 8` for which `a(n)` is odd).
Conjecture (Paul D. Hanna, Dec 08 2004): for even terms, `a(n) = 2*n`, else `a(n) = 2*n+1` when `n`
is in A101591. The entry also notes (Michael Somos, Jul 19 2014) that there does not seem to be a
published proof that `a(n)` is defined for all `n ≥ 8`.

Conventions. The Somos sequence is taken in `ℚ`; all its terms are positive, so the divisions are
exact. `main` quantifies over every `S : ℕ → ℚ` with the initial values and the recurrence (they
determine `S` by strong induction). A term is integral when it is the image of an integer. The
term at which `S` first becomes nonintegral is an index `m` with `S m` nonintegral and `S i`
integral for all `i < m`; the conjecture speaks of `a(n)` for every `n ≥ 8`, so `main` asserts that
such an `m` exists. Since `n` is in A101591 exactly when `a(n)` is odd, the two clauses say: if `m`
is even then `m = 2n`, and if `m` is odd then `m = 2n + 1`. Indices start at `0` as in A101591;
this convention reproduces the listed `a(8), ..., a(47)` (computed with exact rationals).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a030127

theorem main :
    ∀ n : ℕ, 8 ≤ n → ∀ S : ℕ → ℚ, (∀ i, i < n → S i = 1) →
      (∀ m, n ≤ m →
        S m = (∑ j ∈ Finset.Icc 1 (n / 2), S (m - j) * S (m - n + j)) / S (m - n)) →
      ∃ m : ℕ, (¬ ∃ z : ℤ, S m = z) ∧ (∀ i, i < m → ∃ z : ℤ, S i = z) ∧
        (Even m → m = 2 * n) ∧ (Odd m → m = 2 * n + 1) := by
  sorry

end OMA.S_oeis_a030127
