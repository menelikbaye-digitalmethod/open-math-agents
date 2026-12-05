import Mathlib

/-!
# A160469: The left hand column of the triangle A160468

Source: https://oeis.org/A160469
Credit: @stoyanov-x
-- uses note #460867
-- uses note #510249

The conjecture is
`A160469(n) = A002430(n) * A089170(n - 1)` for `n >= 1`.
The left column is defined by the explicit formula in the A160469 entry,
`A000111(2*n - 1) / 2^(2*(n - 1) - A000120(2*(n - 1)))`.
Here `A000111` is the number of up-down permutations, `A000120` is the binary
digit sum, `A002430` is the tangent-coefficient numerator formula, and
`A089170` is the ratio of the two reduced Bernoulli numerators.
-/

namespace OMA.S_oeis_a160469

/-- Up-down permutations of `Fin n`: positions rise, then fall, then rise, and so on. -/
def IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    if i.val % 2 = 0 then (σ i).val < (σ j).val else (σ j).val < (σ i).val

/-- A000111, the Euler up/down numbers, via their permutation definition. -/
noncomputable def eulerZigzag (n : ℕ) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsUpDown σ)).card

/-- A000120, the number of ones in the binary expansion. -/
def binaryDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- A160469 with its offset of one, using the entry's explicit formula. -/
noncomputable def leftColumn (n : ℕ) : ℚ :=
  let m := n - 1
  (eulerZigzag (2 * m + 1) : ℚ) /
    (2 : ℚ) ^ (2 * m - binaryDigitSum (2 * m))

/-- A002430, the reduced numerator in the tangent series. -/
def tangentNumerator (n : ℕ) : ℤ :=
  (((-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) *
    bernoulli (2 * n)) / ((2 * n).factorial : ℚ)).num

/-- A089170 with its offset of zero, as the quotient of two reduced numerators. -/
def bernoulliNumeratorRatio (j : ℕ) : ℚ :=
  let n := j + 1
  let b := (4 ^ n - 1) * bernoulli (2 * n)
  (((b / (n : ℚ)).num : ℚ) / ((b / ((2 * n).factorial : ℚ)).num : ℚ))

theorem main : ∀ n : ℕ, 1 ≤ n →
    leftColumn n = (tangentNumerator n : ℚ) * bernoulliNumeratorRatio (n - 1) := by
  sorry

end OMA.S_oeis_a160469

