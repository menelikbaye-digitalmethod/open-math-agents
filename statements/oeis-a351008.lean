import Mathlib

/-!
# A351008: Wiseman's relation with A122129 and A122130

Source: https://oeis.org/A351008, https://oeis.org/A122129, https://oeis.org/A122130
(OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A351008 (alternately strict partitions): `a(n)` is the number of even-length integer partitions
`y` of `n` such that `y_i > y_{i+1}` for all odd `i` (`y_1 ≥ y_2 ≥ ...`, 1-indexed).
Offset `0`, data `1, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 19, 23, 28, 34, 41, ...`.

A122129 is the expansion of `Sum_{k>=0} x^(k^2) / ((1-x)(1-x^2)...(1-x^(2k)))`, offset `0`, data
`1, 1, 1, 2, 3, 4, 5, 7, 9, 12, 15, 19, 24, ...`.
A122130 is the expansion of `Sum_{k>=1} x^(k^2-1) / ((1-x)(1-x^2)...(1-x^(2k-1)))`, offset `0`,
data `1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11, 14, 18, ...`; below the summation index is shifted
`k ↦ k + 1`, so the summands are `x^(k^2+2k) / ((1-x)...(1-x^(2k+1)))`, `k ≥ 0`.
Both are defined over `ℚ` (where the inverses exist). For the coefficient of `x^n` only the terms
with `k ≤ n` matter, so finite sums over `k ∈ range (n+1)` are used.

Conjecture (Gus Wiseman, Feb 21 2022): `a(n+1) = A122129(n+1) - A122130(n)`.

Conventions. A partition of `n` with `2k` parts is encoded as its parts listed in weakly
decreasing order: a tuple `y : Fin (2k) → ℕ` that is antitone, has positive entries and sums to
`n` (a member of `Finset.Nat.antidiagonalTuple (2k) n`). With 0-indexed positions, the 1-indexed
condition `y_i > y_{i+1}` for odd `i` reads `y j ≠ y (j+1)` (equivalently `>`, as `y` is
antitone) for even `j`. Partitions of `n` have at most `n` parts, so `k ≤ n`.
-/

namespace OMA.S_oeis_a351008

open PowerSeries

/-- The partitions of `n` into `2k` parts with `y_i > y_{i+1}` for odd (1-indexed) `i`. -/
def strictSet (n k : ℕ) : Finset (Fin (2 * k) → ℕ) :=
  (Finset.Nat.antidiagonalTuple (2 * k) n).filter fun y =>
    Antitone y ∧ (∀ j, 0 < y j) ∧
      ∀ j : Fin (2 * k), ∀ h : (j : ℕ) + 1 < 2 * k, Even (j : ℕ) → y j ≠ y ⟨j + 1, h⟩

/-- A351008: number of alternately strict even-length partitions of `n`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (strictSet n k).card

/-- A122129 from its generating function. -/
noncomputable def A122129 (n : ℕ) : ℚ :=
  coeff n (∑ k ∈ Finset.range (n + 1),
    (X : PowerSeries ℚ) ^ (k ^ 2) * ∏ i ∈ Finset.range (2 * k), (1 - X ^ (i + 1))⁻¹)

/-- A122130 from its generating function (summation index shifted by one). -/
noncomputable def A122130 (n : ℕ) : ℚ :=
  coeff n (∑ k ∈ Finset.range (n + 1),
    (X : PowerSeries ℚ) ^ (k ^ 2 + 2 * k) * ∏ i ∈ Finset.range (2 * k + 1), (1 - X ^ (i + 1))⁻¹)

/-- Wiseman's conjecture. -/
theorem main : ∀ n : ℕ, (a (n + 1) : ℚ) = A122129 (n + 1) - A122130 n := by
  sorry

end OMA.S_oeis_a351008
