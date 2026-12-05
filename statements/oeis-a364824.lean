import Mathlib

namespace OMA.S_oeis_a364824

/-- The least prime strictly greater than p + 1. -/
noncomputable def nextPrime (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 2))

/-- Product of the first n terms of A067836. With the empty product 1,
the prime-gap rule also gives the first term 2. -/
noncomputable def prefixProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 => prefixProduct n * (nextPrime (prefixProduct n) - prefixProduct n)

/-- The terms of A067836, using a zero-based argument. -/
noncomputable def term (n : ℕ) : ℕ := nextPrime (prefixProduct n) - prefixProduct n

/-- The one-based prime ranks in A062894. -/
noncomputable def primeRank (n : ℕ) : ℕ := Nat.count Nat.Prime (term n) + 1

/-- A364824 gives the one-based position of the prime of rank k. -/
noncomputable def position (k : ℕ) : ℤ := by
  classical
  exact if h : ∃ n, term n = Nat.nth Nat.Prime (k - 1)
    then (Nat.find h : ℤ) + 1 else -1

/-- The two index operations compose to the identity if A067836 contains only primes. -/
theorem main : (∀ n, Nat.Prime (term n)) →
    ∀ n : ℕ, position (primeRank n) = (n : ℤ) + 1 := by
  sorry

end OMA.S_oeis_a364824
