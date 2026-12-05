/-
OEIS A112486:
Coefficient triangle for polynomials used for e.g.f.s for unsigned Stirling1 diagonals.
Offset: 0,4.
Data: 1, 1, 1, 2, 5, 3, 6, 26, 35, 15, 24, 154, 340, 315, 105, 120, 1044, 3304, 4900, 3465, 945, ...

Recurrence (OEIS Formula):
a(k, m) = (k + m) * a(k - 1, m) + (k + m - 1) * a(k - 1, m - 1) for k >= m >= 0,
with a(0, 0) = 1, a(k, -1) := 0, a(k, m) = 0 if k < m.

Conjecture (Mikhail Kurkov, Apr 21 2025):
Row polynomials are
R(n, x) = Sum_{i=0..n} Sum_{j=0..i} Sum_{k=0..j}
  (n + i)! * Stirling2(n + j - k, j - k) * x^k * (x + 1)^(j - k) * (-1)^(n + j + k)
  / ((n + j - k)! * (i - j)! * k!).
-/

import Mathlib

namespace OMA.S_oeis_a112486

/-- Stirling numbers of the second kind `S(n, k)`. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- Coefficient triangle `a(n, m)` of OEIS A112486 (`n ≥ 0, m ≥ 0`). -/
def a : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (n + 1) * a n 0
  | n + 1, m + 1 => (n + m + 2) * a n (m + 1) + (n + m + 1) * a n m

/-- The `n`-th row polynomial `R(n, x) = ∑_{m=0}^n a(n, m) * x^m` of OEIS A112486. -/
noncomputable def R (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.C (a n m : ℚ) * Polynomial.X ^ m

/-- Mikhail Kurkov's conjectural triple-sum formula for the `n`-th row polynomial `R(n, x)`. -/
noncomputable def RKurkov (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    ∑ j ∈ Finset.range (i + 1),
      ∑ k ∈ Finset.range (j + 1),
        Polynomial.C
          (((n + i).factorial : ℚ) * (stirling2 (n + j - k) (j - k) : ℚ) * (-1 : ℚ) ^ (n + j + k) /
            (((n + j - k).factorial : ℚ) * ((i - j).factorial : ℚ) * (k.factorial : ℚ))) *
          (Polynomial.X ^ k * (Polynomial.X + 1) ^ (j - k))

/-- Mikhail Kurkov's conjecture for OEIS A112486:
for every `n ≥ 0`, the `n`-th row polynomial `R(n, x)` equals the triple sum `RKurkov n`. -/
theorem main : ∀ n : ℕ, R n = RKurkov n := by
  sorry

end OMA.S_oeis_a112486
