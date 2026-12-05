import Mathlib

/-!
# Closed forms for row polynomials of A112486 and A112493 via Stirling numbers

Let `T1(n, k)` (OEIS A112486) and `T2(n, k)` (OEIS A112493) be the integer triangles defined by
`T1(0, k) = δ_{0,k}`, `T1(n, -1) = 0`, `T1(n, k) = (n + k) T1(n - 1, k) + (n + k - 1) T1(n - 1, k - 1)`,
and
`T2(0, k) = δ_{0,k}`, `T2(n, -1) = 0`, `T2(n, k) = (k + 1) T2(n - 1, k) + (n + k - 1) T2(n - 1, k - 1)`.
For each `n : ℕ`, let `R1(n, x)` and `R2(n, x)` be the triple sums involving Stirling numbers of the
second and (unsigned) first kind respectively. Then `R1 n = ∑ k ≤ n, T1 n k * X ^ k` and
`R2 n = ∑ k ≤ n, T2 n k * X ^ k` in `Polynomial ℚ`.

Source: https://mathoverflow.net/questions/490377
Credit: @CydeWeys
-/

namespace OMA.S_mo_490377

/-- OEIS A112486 triangle `T1(n, k)`. -/
def T1 : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    if k < 0 then 0
    else ((n + 1 : ℤ) + k) * T1 n k + ((n + 1 : ℤ) + k - 1) * T1 n (k - 1)

/-- OEIS A112493 triangle `T2(n, k)`. -/
def T2 : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    if k < 0 then 0
    else (k + 1) * T2 n k + ((n + 1 : ℤ) + k - 1) * T2 n (k - 1)

/-- Triple-sum polynomial `R1(n, X)` using Stirling numbers of the second kind. -/
noncomputable def R1 (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1),
    Polynomial.C
      (((Nat.stirlingSecond (n + j - k) (j - k) * (n + i).factorial : ℕ) : ℚ) *
        ((-1 : ℚ) ^ (n + j + k)) /
        (((n + j - k).factorial * (i - j).factorial * k.factorial : ℕ) : ℚ)) *
      Polynomial.X ^ k * (Polynomial.X + 1) ^ (j - k)

/-- Triple-sum polynomial `R2(n, X)` using unsigned Stirling numbers of the first kind. -/
noncomputable def R2 (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (j + 1),
    Polynomial.C
      (((Nat.stirlingFirst (n + j - k) (j - k) * (n + i).factorial : ℕ) : ℚ) *
        ((-1 : ℚ) ^ (n + j + k)) /
        (((n + j - k).factorial * (i - j).factorial * k.factorial : ℕ) : ℚ)) *
      Polynomial.X ^ k * (Polynomial.X + 1) ^ (j - k)

/-- Closed-form triple sums `R1 n` and `R2 n` equal the row polynomials of `T1` and `T2`. -/
theorem main : ∀ n : ℕ,
    R1 n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (T1 n k : ℚ) * Polynomial.X ^ k ∧
    R2 n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (T2 n k : ℚ) * Polynomial.X ^ k := by
  sorry

end OMA.S_mo_490377
