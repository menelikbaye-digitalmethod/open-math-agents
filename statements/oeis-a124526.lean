import Mathlib

/-!
# A124526: Triangle `T(n, k) = A049020(⌊n/2⌋, k) * A049020(⌊(n+1)/2⌋, k)` and mixed-block set partitions

Source: https://oeis.org/A124526

`1, 1, 1, 1, 2, 3, 4, 9, 1, 10, 30, 6, 25, 100, 36, 1, …` (offset `0`, row `n` has `⌊n/2⌋ + 1`
terms for `0 ≤ k ≤ ⌊n/2⌋`): triangle read by rows where
`T(n, k) = A049020(⌊n/2⌋, k) * A049020(⌊(n+1)/2⌋, k)`, with
`A049020(n, k) = Sum_{i=0..n} S2(n, i) * C(i, k)`.
Conjecture (OEIS A124526 / Paul D. Hanna on A124418): `A124418(n, k) = k! * T(n, k)` for all
`n ≥ 0` and `0 ≤ k ≤ ⌊n/2⌋`, where `A124418(n, k)` is the number of set partitions of `{1, …, n}`
having exactly `k` blocks containing both odd and even entries.

## Encoding

* `a049020 n k` is `∑ i ∈ Finset.range (n + 1), Nat.stirlingSecond n i * Nat.choose i k`.
* `T n k` is `a049020 (n / 2) k * a049020 ((n + 1) / 2) k`.
* `isMixed B` holds iff the block `B : Finset ℕ` contains both an even and an odd integer.
* `a124418 n k` is the number of `P : Finpartition (Finset.Icc 1 n)` having exactly `k` blocks
  satisfying `isMixed`.
* `main` states `∀ n k : ℕ, k ≤ n / 2 → a124418 n k = Nat.factorial k * T n k`.
-/

namespace OMA.S_oeis_a124526

/-- A049020: `Sum_{i=0..n} S2(n, i) * C(i, k)`, where `S2` is the Stirling number of the
second kind. -/
def a049020 (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), Nat.stirlingSecond n i * Nat.choose i k

/-- A124526 (offset `0`, `0 ≤ k ≤ ⌊n/2⌋`):
`T(n, k) = A049020(⌊n/2⌋, k) * A049020(⌊(n+1)/2⌋, k)`. -/
def T (n k : ℕ) : ℕ :=
  a049020 (n / 2) k * a049020 ((n + 1) / 2) k

/-- A block of natural numbers is mixed if it contains both an even and an odd element. -/
abbrev isMixed (B : Finset ℕ) : Prop :=
  (∃ x ∈ B, x % 2 = 0) ∧ (∃ y ∈ B, y % 2 = 1)

/-- A124418 (offset `0`, `0 ≤ k ≤ ⌊n/2⌋`): number of partitions of `{1, …, n}` having
exactly `k` blocks containing both odd and even entries. -/
def a124418 (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finpartition (Finset.Icc 1 n))).filter
    (fun P => (P.parts.filter isMixed).card = k)).card

theorem main : ∀ n k : ℕ, k ≤ n / 2 → a124418 n k = Nat.factorial k * T n k := by
  sorry

end OMA.S_oeis_a124526
