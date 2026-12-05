import Mathlib

/-!
# A prime neighborhood-gap sequence

Source: https://oeis.org/A389677
Credit: @stoyanov-x

For each `n`, OEIS A389676 takes the minimum of
`prime(n-i) + prime(n+i)` over `1 <= i < n`. OEIS A389677 subtracts twice
the `n`-th prime from this minimum.

The source states Pomerance's conjecture that this sequence has an infinite
limsup. The theorem below uses the equivalent formulation that, for every
integer bound, the sequence exceeds that bound frequently along `atTop`.
-/

open Filter
open scoped Topology

namespace OMA.S_oeis_a389677

/-- The `n`-th prime under the OEIS offset convention `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- `A389676(n)`: the minimum of `prime(n-i) + prime(n+i)` over `0 < i < n`. -/
noncomputable def nearbyPrimeSum (n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ i : ℕ, 0 < i ∧ i < n ∧
    s = prime (n - i) + prime (n + i)}

/-- `A389677(n) = A389676(n) - 2 * prime(n)`, with values in the integers
because the difference is signed. -/
noncomputable def a (n : ℕ) : ℤ :=
  (nearbyPrimeSum n : ℤ) - 2 * (prime n : ℤ)

/-- **Pomerance's conjecture for OEIS A389677.** The sequence has infinite
limsup. -/
theorem main :
    ∀ M : ℤ, ∃ᶠ n in atTop, M ≤ a n := by
  sorry

end OMA.S_oeis_a389677
