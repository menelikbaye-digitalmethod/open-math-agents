import Mathlib

/-!
# OEIS A379442: neighbours whose prime exponents differ by exactly one

Source: https://oeis.org/A379442
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive number that shares
a factor with `a(n-1)` such that the exponents of each distinct prime factor of `a(n-1)` differ
by one from those of the same prime factors of `a(n)`, while the exponents of each distinct
prime factor of `a(n)` differ by one from those of the same prime factors of `a(n-1)`
(`1, 2, 4, 6, 9, 3, 18, 12, 8, 16, 24, 20, …`). Conjecture: the sequence is a permutation of the
positive integers.

Conventions:
* The OEIS name says "for `a(n) > 2`"; the recursion is meant for indices `n > 2`
  (`a(1)`, `a(2)` are given).
* The exponent of a prime `p` in `x` is `x.factorization p` (`0` if `p ∤ x`). The condition
  says: for every prime `p` dividing `a(n-1)` or `a(n)`, the two exponents of `p` differ by
  exactly one. (This reading reproduces the OEIS data, e.g. `6 → 9` and `3 → 18`.)
* "Shares a factor with `x`" means `¬ Nat.Coprime m x`.
* The sequence is `a : ℕ → ℕ` with offset 1 (`a 0` is ignored), specified relationally; it is
  determined by recursion on `n`, granted that a candidate exists at every step, which the
  source takes for granted.
* "Permutation of the positive integers": `a` is injective on `n ≥ 1` and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a379442

/-- For every prime dividing `x` or `m`, the exponents in `x` and `m` differ by exactly one. -/
def ExpDiffOne (x m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ x ∨ p ∣ m) →
    (x.factorization p = m.factorization p + 1 ∨ m.factorization p = x.factorization p + 1)

/-- `a` satisfies the defining rule of A379442 (offset 1). -/
def IsA379442 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n : ℕ, 3 ≤ n →
      IsLeast {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n → a j ≠ m) ∧
          ¬ Nat.Coprime m (a (n - 1)) ∧ ExpDiffOne (a (n - 1)) m} (a n)

/-- A379442 is a permutation of the positive integers. -/
theorem main : ∀ a : ℕ → ℕ, IsA379442 a →
    Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a379442
