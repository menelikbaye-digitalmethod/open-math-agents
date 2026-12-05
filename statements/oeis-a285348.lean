import Mathlib

/-!
# OEIS A285348: a(n) = A285349(n) - A138518(n) for n > 0

Source: https://oeis.org/A285348
Credit: @max-otc

Claim: with r the Rogers-Ramanujan continued fraction, a(n) = A285349(n) - A138518(n) for all n > 0 (Baruchel's conjecture).
Conventions: the series are over ℚ, indexed from 0. The factor q^(1/5) of r(q) cancels in r(q^2)/r(q)^2 and is dropped in r(q)^2/r(q^2).
So H(q) = prod_{n≥0} (1-q^(5n+1))(1-q^(5n+4)) / ((1-q^(5n+2))(1-q^(5n+3))), and
A285348 = H(q^2)/H(q)^2, A285349 = H(q)^2/H(q^2), and A138518 = (phi(-q)/phi(-q^5))^2.
The infinite product is defined coefficientwise from the finite product with factors n < m+1, which is exact for coefficient m.
-/

namespace OMA.S_oeis_a285348

open PowerSeries

/-- Finite partial product of the Rogers-Ramanujan product with factors n < N. -/
noncomputable def Hpart (N : ℕ) : PowerSeries ℚ :=
  ∏ n ∈ Finset.range N,
    ((1 - X ^ (5 * n + 1)) * (1 - X ^ (5 * n + 4)) *
      ((1 - X ^ (5 * n + 2)) * (1 - X ^ (5 * n + 3)))⁻¹)

/-- The series H(q) (r(q) without its q^(1/5) factor). -/
noncomputable def H : PowerSeries ℚ :=
  PowerSeries.mk fun m => coeff m (Hpart (m + 1))

/-- The series H(q^2). -/
noncomputable def H2 : PowerSeries ℚ :=
  PowerSeries.mk fun m => if 2 ∣ m then coeff (m / 2) H else 0

/-- phi(-q) = sum over n in ℤ of (-1)^n q^(n^2). -/
noncomputable def phi : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if Nat.sqrt m * Nat.sqrt m = m then
      (if m = 0 then 1 else 2 * (-1 : ℚ) ^ (Nat.sqrt m))
    else 0

/-- phi(-q^5). -/
noncomputable def phi5 : PowerSeries ℚ :=
  PowerSeries.mk fun m => if 5 ∣ m then coeff (m / 5) phi else 0

/-- A285348: expansion of H(q^2)/H(q)^2. -/
noncomputable def a (n : ℕ) : ℚ := coeff n (H2 * (H ^ 2)⁻¹)

/-- A285349: expansion of H(q)^2/H(q^2). -/
noncomputable def b (n : ℕ) : ℚ := coeff n (H ^ 2 * H2⁻¹)

/-- A138518: expansion of (phi(-q)/phi(-q^5))^2. -/
noncomputable def c (n : ℕ) : ℚ := coeff n (phi ^ 2 * (phi5 ^ 2)⁻¹)

theorem main : ∀ n : ℕ, 0 < n → a n = b n - c n := by
  sorry

end OMA.S_oeis_a285348
