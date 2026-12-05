import Mathlib

/-!
# OEIS A285349: a(n) = A138518(n) + A285348(n) for n > 0

Source: https://oeis.org/A285349
Credit: @max-otc

Claim (conjectured on the site): a(n) = A138518(n) + A285348(n) for all n > 0, where
a = A285349 is r(q)^2 / r(q^2), A285348 is r(q^2) / r(q)^2, and A138518 is
(phi(-q) / phi(-q^5))^2, all as power series in q with offset 0.
Conventions: the factor q^(1/5) of r(q) cancels in both ratios, so only the infinite product part
of r is used. Each coefficient of q^n is computed from products truncated at n+1 factors, which
is exact because later factors are 1 modulo q^(n+1). phi(-q) = 1 + 2 * sum_{k>=1} (-1)^k q^(k^2),
truncated likewise.
-/

namespace OMA.S_oeis_a285349

open PowerSeries

/-- Geometric series 1/(1 - X^m) for m ≥ 1. -/
noncomputable def geo (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => if m ∣ i then (1 : ℤ) else 0

/-- Truncated product (N factors) of the Rogers-Ramanujan product part of r(q^s). -/
noncomputable def R (s N : ℕ) : PowerSeries ℤ :=
  ∏ n ∈ Finset.range N,
    ((1 - X ^ (s * (5 * n + 4))) * (1 - X ^ (s * (5 * n + 1))) *
      geo (s * (5 * n + 3)) * geo (s * (5 * n + 2)))

/-- Truncated product (N factors) of the reciprocal of R. -/
noncomputable def Rinv (s N : ℕ) : PowerSeries ℤ :=
  ∏ n ∈ Finset.range N,
    (geo (s * (5 * n + 4)) * geo (s * (5 * n + 1)) *
      (1 - X ^ (s * (5 * n + 3))) * (1 - X ^ (s * (5 * n + 2))))

/-- A285349: coefficient of q^n in r(q)^2 / r(q^2). -/
noncomputable def a285349 (n : ℕ) : ℤ :=
  PowerSeries.coeff n (R 1 (n + 1) ^ 2 * Rinv 2 (n + 1))

/-- A285348: coefficient of q^n in r(q^2) / r(q)^2. -/
noncomputable def a285348 (n : ℕ) : ℤ :=
  PowerSeries.coeff n (R 2 (n + 1) * Rinv 1 (n + 1) ^ 2)

/-- Truncated phi(-q^s) = 1 + 2 * sum_{k=1}^{N} (-1)^k q^(s k^2). -/
noncomputable def phiNeg (s N : ℕ) : PowerSeries ℤ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 N, (-1 : PowerSeries ℤ) ^ k * X ^ (s * k ^ 2)

/-- A138518: coefficient of q^n in (phi(-q) / phi(-q^5))^2. -/
noncomputable def a138518 (n : ℕ) : ℤ :=
  PowerSeries.coeff n ((phiNeg 1 (n + 1) * PowerSeries.invOfUnit (phiNeg 5 (n + 1)) 1) ^ 2)

theorem main : ∀ n : ℕ, 0 < n → a285349 n = a138518 n + a285348 n := by
  sorry

end OMA.S_oeis_a285349
