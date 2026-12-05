import Mathlib

/-!
# A122134: Wiseman's partition interpretation (known result, Connor 1975)

Source: https://oeis.org/A122134 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A122134 is the expansion (over `ℚ`, where the inverses exist) of `Sum_{k>=0} x^(k^2+k) / ((1-x)(1-x^2)...(1-x^(2k)))`.
Offset `0`, data `1, 0, 1, 1, 2, 2, 4, 4, 6, 7, 10, 11, 16, 18, 24, 28, 36, 42, 54, ...`.
For the coefficient of `x^n` only the terms with `k ≤ n` matter (the others start at
`x^(k^2+k)` with `k^2 + k > n`), so we use the finite sum over `k ∈ range (n+1)`.

Conjecture (Gus Wiseman, Feb 26 2022): `a(n)` is also the number of even-length integer
partitions `y` of `n` such that `y_i != y_{i+1}` for all even `i` (`y_1 ≥ y_2 ≥ ...`, 1-indexed).
For example `a(9) = 7`: `54, 63, 72, 81, 3321, 4311, 5211`.

This is a KNOWN RESULT: see W. G. Connor, Partition theorems related to some identities of Rogers
and Watson, Trans. AMS 214 (1975), Proposition 3 (as noted in the entry by Peter Bala).

Conventions. A partition of `n` with `2k` parts is encoded as its parts listed in weakly
decreasing order: a tuple `y : Fin (2k) → ℕ` that is antitone, has positive entries and sums to
`n` (a member of `Finset.Nat.antidiagonalTuple (2k) n`). With 0-indexed positions, the 1-indexed
condition `y_i != y_{i+1}` for even `i` reads `y j != y (j+1)` for odd `j`. Partitions of `n` have
at most `n` parts, so `k ≤ n`.
-/

namespace OMA.S_oeis_a122134

open PowerSeries

/-- The partitions of `n` into `2k` parts with `y_i != y_{i+1}` for even (1-indexed) `i`. -/
def wisemanSet (n k : ℕ) : Finset (Fin (2 * k) → ℕ) :=
  (Finset.Nat.antidiagonalTuple (2 * k) n).filter fun y =>
    Antitone y ∧ (∀ j, 0 < y j) ∧
      ∀ j : Fin (2 * k), ∀ h : (j : ℕ) + 1 < 2 * k, Odd (j : ℕ) → y j ≠ y ⟨j + 1, h⟩

/-- Number of even-length partitions of `n` with Wiseman's condition. -/
def wiseman (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (wisemanSet n k).card

/-- A122134 from its generating function. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (∑ k ∈ Finset.range (n + 1),
    (X : PowerSeries ℚ) ^ (k ^ 2 + k) * ∏ i ∈ Finset.range (2 * k), (1 - X ^ (i + 1))⁻¹)

/-- Wiseman's conjecture (known result, Connor 1975, Proposition 3). -/
theorem main : ∀ n : ℕ, (wiseman n : ℚ) = a n := by
  sorry

end OMA.S_oeis_a122134
