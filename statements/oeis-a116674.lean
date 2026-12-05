import Mathlib

/-!
# OEIS A116674: partitions into odd parts with k distinct parts

Source: https://oeis.org/A116674
Credit: Sudharsan Rajendiran

A116674 is the triangle `T(n,k)` (`n ≥ 1`, `k ≥ 1`) counting the partitions of `n` into odd parts
having exactly `k` distinct parts. Gus Wiseman conjectured (Jun 24 2025) that `T(n,k)` is also the
number of strict integer partitions of `n` with exactly `k` maximal runs of consecutive parts
decreasing by 1.

Conventions: partitions are `Nat.Partition n`, with multiset of parts `p.parts`. The number of
distinct parts is `p.parts.toFinset.card`. A strict partition is one with `p.parts.Nodup`; each
maximal run of consecutive parts `x, x-1, ..., y` has a unique largest part `x`, characterised by
`x + 1` not being a part, so the number of maximal runs is the number of parts `x` with
`x + 1 ∉ p.parts`. We state the identity for all `n ≥ 1`, `k ≥ 1` (outside the triangle, i.e. for
`k^2 > n`, both counts are `0`).
-/

namespace OMA.S_oeis_a116674

/-- A116674: `T(n,k)`, the number of partitions of `n` into odd parts with exactly `k` distinct
parts. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n =>
    (∀ i ∈ p.parts, Odd i) ∧ p.parts.toFinset.card = k).card

/-- The number of strict partitions of `n` with exactly `k` maximal runs of consecutive parts
decreasing by 1. -/
def R (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n =>
    p.parts.Nodup ∧ (p.parts.toFinset.filter fun x => x + 1 ∉ p.parts).card = k).card

theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T n k = R n k := by
  sorry

end OMA.S_oeis_a116674
