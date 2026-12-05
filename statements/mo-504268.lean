import Mathlib

/-!
# Identities of Bernoulli numbers from rank 2 simple Lie algebras

Source: https://mathoverflow.net/questions/504268
Credit: @zarnab222-dev

The source states that identity (B) holds for every positive integer n and asks (Q1) for a direct proof:
-B_{8n+2}/(3(8n+2)) (1+2^{-1-4n}) [f_B(x)^{2n} log f_B(x)][x^{1+6n}]
  = sum_{k=0}^{4n} [f_B(x)^{2n}][x^k] B_{1+k+2n}/(1+k+2n) B_{6n-k+1}/(6n-k+1),
with f_B(x) = (1+x)(1+2x) and [g][x^m] the coefficient of x^m in the expansion at 0.
This states identity (B) for the cases 1 <= n <= 12 only (n = 0 is excluded, as in the source, where it fails).
Conventions: B_m is Mathlib bernoulli m (with B_1 = -1/2; only indices at least 3 occur, so the sign
convention of B_1 does not matter); f_B is the power series (1+X)(1+2X) over the rationals; log f_B(x) is
written as log(1+x) + log(1+2x), that is PowerSeries.log plus its rescaling by 2; 2^{-1-4n} is 1/2^{1+4n}.
-/

namespace OMA.S_mo_504268

open PowerSeries

/-- The polynomial f_B(x) = (1+x)(1+2x), viewed as a power series over the rationals. -/
noncomputable def fB : PowerSeries ℚ := (1 + X) * (1 + 2 * X)

/-- The power series of log f_B(x) = log(1+x) + log(1+2x). -/
noncomputable def logfB : PowerSeries ℚ := PowerSeries.log ℚ + rescale (2 : ℚ) (PowerSeries.log ℚ)

theorem main : ∀ n ∈ Finset.Icc 1 12,
    -bernoulli (8 * n + 2) / (3 * ((8 * n + 2 : ℕ) : ℚ)) * (1 + 1 / (2 : ℚ) ^ (1 + 4 * n)) *
        coeff (1 + 6 * n) (fB ^ (2 * n) * logfB) =
      ∑ k ∈ Finset.range (4 * n + 1), coeff k (fB ^ (2 * n)) *
        (bernoulli (1 + k + 2 * n) / ((1 + k + 2 * n : ℕ) : ℚ)) *
        (bernoulli (6 * n - k + 1) / ((6 * n - k + 1 : ℕ) : ℚ)) := by
  sorry

end OMA.S_mo_504268
