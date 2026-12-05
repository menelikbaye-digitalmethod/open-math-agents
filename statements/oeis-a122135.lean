import Mathlib

/-!
# A122135: Wiseman's partition interpretation (known result, Connor 1975)

Source: https://oeis.org/A122135 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A122135 is the expansion of `f(x, -x^4) / phi(-x^2)`; the entry gives the g.f.
`Sum_{k>=0} x^(k^2+k) / ((1-x)(1-x^2)...(1-x^(2k+1)))`, which we use as the definition (over
`ℚ`, where the inverses exist). Offset `0`, data
`1, 1, 2, 2, 3, 4, 6, 7, 10, 12, 16, 20, 26, 31, 40, 48, 60, 72, 89, 106, ...`.
For the coefficient of `x^n` only the terms with `k ≤ n` matter (the others start at
`x^(k^2+k)` with `k^2 + k > n`), so we use the finite sum over `k ∈ range (n+1)`.

Conjecture (Gus Wiseman, Feb 26 2022): `a(n)` is also the number of integer partitions `y` of `n`
such that `y_i > y_{i+1}` for all even `i` (`y_1 ≥ y_2 ≥ ...`, 1-indexed).
For example `a(9) = 12`: `9, 54, 63, 72, 81, 432, 441, 531, 621, 3321, 4311, 5211`.

This is a KNOWN RESULT: see W. G. Connor, Partition theorems related to some identities of Rogers
and Watson, Trans. AMS 214 (1975), Proposition 4 (as noted in the entry by Peter Bala).

Conventions. A partition of `n` with `L` parts is encoded as its parts listed in weakly
decreasing order: a tuple `y : Fin L → ℕ` that is antitone, has positive entries and sums to `n`
(a member of `Finset.Nat.antidiagonalTuple L n`). With 0-indexed positions, the 1-indexed
condition `y_i > y_{i+1}` for even `i` reads `y j ≠ y (j+1)` (equivalently `>`, as `y` is
antitone) for odd `j`. Partitions of `n` have at most `n` parts, so `L ≤ n`.
-/

namespace OMA.S_oeis_a122135

open PowerSeries

/-- The partitions of `n` into `L` parts with `y_i > y_{i+1}` for even (1-indexed) `i`. -/
def wisemanSet (n L : ℕ) : Finset (Fin L → ℕ) :=
  (Finset.Nat.antidiagonalTuple L n).filter fun y =>
    Antitone y ∧ (∀ j, 0 < y j) ∧
      ∀ j : Fin L, ∀ h : (j : ℕ) + 1 < L, Odd (j : ℕ) → y j ≠ y ⟨j + 1, h⟩

/-- Number of partitions of `n` with Wiseman's condition. -/
def wiseman (n : ℕ) : ℕ := ∑ L ∈ Finset.range (n + 1), (wisemanSet n L).card

/-- A122135 from its generating function. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (∑ k ∈ Finset.range (n + 1),
    (X : PowerSeries ℚ) ^ (k ^ 2 + k) * ∏ i ∈ Finset.range (2 * k + 1), (1 - X ^ (i + 1))⁻¹)

/-- Wiseman's conjecture (known result, Connor 1975, Proposition 4). -/
theorem main : ∀ n : ℕ, (wiseman n : ℚ) = a n := by
  sorry

end OMA.S_oeis_a122135
