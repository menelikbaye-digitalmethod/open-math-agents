import Mathlib

/-!
# A258838: Practical numbers q with q-1 and q+1 twin primes

Source: https://oeis.org/A258838
Credit: @trnorga

A term of A258838 is a practical number `q` such that `q - 1` and `q + 1` are both prime;
Sun calls such a triple `{q - 1, q, q + 1}` a sandwich of the second kind. The first terms are
4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, ...

The comment on the entry (attributed there to the conjecture of A258836) states that the set
`{a(m)/a(n) : m, n = 1, 2, 3, ...}`, i.e. the set of all ratios of two terms of this sequence,
coincides with the set of all positive rational numbers; the entry adds that this implies that
the sequence has infinitely many terms. That is the statement below: for all positive integers
`a` and `b` there are terms `q`, `q'` of the sequence with `a / b = q' / q`, i.e. `a * q = b * q'`.
(Infiniteness is a consequence and is recorded here only as a remark, not as a conjunct.)

Conventions: the OEIS page uses `1` as practical and counts `1` as an empty sum of divisors;
`q - 1` and `q + 1` are taken in `ℕ`, and the terms are all `> 2`, so no truncation occurs.
-/

namespace OMA.S_oeis_a258838

/-- `n` is practical: `0 < n` and every `k` with `1 ≤ k ≤ n` is a sum of distinct
positive divisors of `n` (A005153). -/
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ ∑ i ∈ s, i = k

/-- `q` is a term of A258838: practical, with `q - 1` and `q + 1` twin primes. -/
def IsSandwichOfSecondKind (q : ℕ) : Prop :=
  IsPractical q ∧ (q - 1).Prime ∧ (q + 1).Prime

theorem main :
    ∀ a b : ℕ, 0 < a → 0 < b →
      ∃ q q' : ℕ, IsSandwichOfSecondKind q ∧ IsSandwichOfSecondKind q' ∧ a * q = b * q' := by
  sorry

end OMA.S_oeis_a258838
