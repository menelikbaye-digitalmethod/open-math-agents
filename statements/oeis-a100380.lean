import Mathlib

/-!
# A100380: primes as a signed prime plus or minus a primorial

Source: https://oeis.org/A100380
Credit: @stoyanov-x

For `k`, `primePrimorial k` is the product of the first `k` primes, with
`primePrimorial 0 = 1`. The source conjectures that every prime is a signed
sum of a prime and such a primorial.
-/

namespace OMA.S_oeis_a100380

/-- The product of the first `k` primes. -/
noncomputable def primePrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- The `n`-th prime, with numbering beginning at 0 as in `Nat.nth`. -/
noncomputable def primeAt (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

theorem main :
    ∀ q : ℕ, q.Prime → ∃ k n : ℕ,
      (q : ℤ) = (primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = (primePrimorial k : ℤ) - (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) + (primeAt n : ℤ) ∨
      (q : ℤ) = -(primePrimorial k : ℤ) - (primeAt n : ℤ) := by
  sorry

end OMA.S_oeis_a100380
