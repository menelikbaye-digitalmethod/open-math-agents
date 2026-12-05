import Mathlib

/-!
# A073602: Greedy distinct primes with partial sums divisible by the n-th prime

Source: https://oeis.org/A073602
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

a(n) is the smallest prime different from a(k) for k < n such that sum(a(j), j=1..n)
is a multiple of the n-th prime.
Conjecture: Every prime belongs to this sequence.
-/

namespace OMA.S_oeis_a073602

/-- The greedy sequence `a` (0-indexed: `a n` corresponds to the `(n+1)`-th term,
making the sum of the first `n+1` terms divisible by `Nat.nth Nat.Prime n`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.strongRecOn n fun m ih =>
    sInf { p : ℕ | Nat.Prime p ∧
      (∀ k (hk : k < m), p ≠ ih k hk) ∧
      Nat.nth Nat.Prime m ∣
        (∑ k ∈ Finset.range m, if hk : k < m then ih k hk else 0) + p }

theorem main :
    ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, a n = p := by
  sorry

end OMA.S_oeis_a073602
