import Mathlib

/-!
# OEIS A261878: distinct fractional parts of the sums 1/j + ... + 1/k

Source: https://oeis.org/A261878
Credit: Sudharsan Rajendiran

A261878(n) is the number of distinct fractional parts of the sums `1/j + ... + 1/k` with
`1 ≤ j ≤ k ≤ n`, where the fractional part of `x` is `x - floor(x)` (offset 1). Zhi-Wei Sun
conjectured (Sep 09 2015):

(i) If `1/j+...+1/k` and `1/s+...+1/t` have the same fractional part with
`0 < min{2,k} ≤ j ≤ k`, `0 < min{2,t} ≤ s ≤ t` and `j ≤ s`, but the ordered pairs `(j,k)` and
`(s,t)` are different, then `1/j+...+1/k = 1 + 1/s+...+1/t`; moreover `(j,k), (s,t)` is one of
`(2,6), (4,5)`; `(2,4), (12,12)`; `(2,11), (5,12)`; `(3,20), (7,19)`.

(ii) Let `a > b ≥ 0` and `m > 0` be integers with `gcd(a,b) = 1 < max{a,m}`. Then the numbers
`sum_{i=j..k} 1/(a i - b)^m` with `1 ≤ j ≤ k` (and `j > 1` if `k > a - b = 1`) have pairwise
distinct fractional parts.

The entry notes that (i) implies `a(n) = n(n-1)/2 - 3` for all `n > 20`. We state (i), (ii) and this
formula as a conjunction.

Conventions: `H j k = ∑ i ∈ [j, k], 1/i` in `ℚ`; fractional parts are `Int.fract`. The condition
`0 < min{2,k} ≤ j` is written `0 < min 2 k ∧ min 2 k ≤ j`. In (ii), `S a b m j k` is
`∑ i ∈ [j, k], 1/(a i - b)^m` in `ℚ`, and the side condition reads
`k > 1 ∧ a - b = 1 → j > 1`; distinct fractional parts means equal fractional parts force equal
index pairs.
-/

namespace OMA.S_oeis_a261878

/-- `H j k = 1/j + ... + 1/k` (empty sum `0` if `k < j`). -/
def H (j k : ℕ) : ℚ := ∑ i ∈ Finset.Icc j k, (1 : ℚ) / i

/-- A261878(n): the number of distinct fractional parts of `H j k` with `1 ≤ j ≤ k ≤ n`. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2)).image
    (fun p => Int.fract (H p.1 p.2))).card

/-- `S a b m j k = ∑_{i=j..k} 1/(a i - b)^m`, as a rational number. -/
def S (a b m j k : ℕ) : ℚ := ∑ i ∈ Finset.Icc j k, (1 : ℚ) / ((a : ℚ) * i - b) ^ m

/-- Sun's conjecture: parts (i) and (ii), and the consequence `a(n) = n(n-1)/2 - 3` for `n > 20`. -/
theorem main :
    (∀ j k s t : ℕ, 0 < min 2 k → min 2 k ≤ j → j ≤ k → 0 < min 2 t → min 2 t ≤ s → s ≤ t →
      j ≤ s → (j, k) ≠ (s, t) → Int.fract (H j k) = Int.fract (H s t) →
        H j k = 1 + H s t ∧
          (((j, k) = (2, 6) ∧ (s, t) = (4, 5)) ∨ ((j, k) = (2, 4) ∧ (s, t) = (12, 12)) ∨
            ((j, k) = (2, 11) ∧ (s, t) = (5, 12)) ∨ ((j, k) = (3, 20) ∧ (s, t) = (7, 19)))) ∧
    (∀ a b m : ℕ, b < a → 0 < m → Nat.gcd a b = 1 → 1 < max a m →
      ∀ j k j' k' : ℕ, 1 ≤ j → j ≤ k → (1 < k ∧ a - b = 1 → 1 < j) →
        1 ≤ j' → j' ≤ k' → (1 < k' ∧ a - b = 1 → 1 < j') →
          Int.fract (S a b m j k) = Int.fract (S a b m j' k') → j = j' ∧ k = k') ∧
    (∀ n : ℕ, 20 < n → a n = n * (n - 1) / 2 - 3) := by
  sorry

end OMA.S_oeis_a261878
