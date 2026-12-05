import Mathlib

/-!
# Asymptotics of a non-constant order quadratic recurrence relation in two variables

Source: https://mathoverflow.net/questions/457613
Credit: @zarnab222-dev

The source defines gamma(H, n) = sum_{K=0}^{floor(H/2)} gamma(K, n-1) gamma(H-K, n-1) with gamma(0, n) = 1,
gamma(1, 0) = 1 and gamma(H, 0) = 0 for H >= 2, gives a table of gamma(H, n) for n <= 5, H <= 8, and states
that the first polynomials in n are gamma(1,n) = 1, gamma(2,n) = n, gamma(3,n) = (n-1)n/2,
gamma(4,n) = (n-1)^2 n/2, gamma(5,n) = (n-2)(n-1)^2 n/4, gamma(6,n) = (n-2)(n-1)n(8n^2-21n+11)/40,
gamma(7,n) = (n-2)(n-1)n(14n^3-69n^2+100n-37)/120.
This states the table (n <= 5, H <= 8) and these seven polynomial formulas for every n >= 0.
Conventions: `gamma` takes the recurrence for every n >= 1 and every H >= 0 (for H = 0 it gives
gamma(0, n) = gamma(0, n-1)^2 = 1, the source's boundary value); the formulas are read in the rationals.
-/

namespace OMA.S_mo_457613

/-- The recurrence of the source. -/
def gamma : ℕ → ℕ → ℕ
  | H, 0 => if H ≤ 1 then 1 else 0
  | H, n + 1 => ∑ K ∈ Finset.range (H / 2 + 1), gamma K n * gamma (H - K) n

/-- The table of the source: row n lists gamma(0, n), ..., gamma(8, n). -/
def table : List (List ℕ) :=
  [[1, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, 0, 0, 0, 0, 0, 0],
   [1, 1, 2, 1, 1, 0, 0, 0, 0],
   [1, 1, 3, 3, 6, 3, 3, 1, 1],
   [1, 1, 4, 6, 18, 18, 33, 31, 56],
   [1, 1, 5, 10, 40, 60, 159, 244, 651]]

theorem main : (∀ n ≤ 5, ∀ H ≤ 8, gamma H n = (table.getD n []).getD H 0) ∧
    ∀ n : ℕ, (gamma 1 n : ℚ) = 1 ∧
      (gamma 2 n : ℚ) = (n : ℚ) ∧
      (gamma 3 n : ℚ) = ((n : ℚ) - 1) * n / 2 ∧
      (gamma 4 n : ℚ) = ((n : ℚ) - 1) ^ 2 * n / 2 ∧
      (gamma 5 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) ^ 2 * n / 4 ∧
      (gamma 6 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (8 * (n : ℚ) ^ 2 - 21 * n + 11) / 40 ∧
      (gamma 7 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (14 * (n : ℚ) ^ 3 - 69 * (n : ℚ) ^ 2 + 100 * n - 37) / 120 := by
  sorry

end OMA.S_mo_457613
