import Mathlib

/-!
# MathOverflow 338876: the product s_p = Prod_{k=1}^{(p-1)/2} (e^{2 pi i/12} - e^{2 pi i k^2/p})

Source: https://mathoverflow.net/questions/338876
Credit: Sudharsan Rajendiran

Zhi-Wei Sun considers, for primes p > 3, s_p = Prod_{k=1}^{(p-1)/2} (e^{2 pi i/12} - e^{2 pi i k^2/p})
and conjectures closed forms or sign patterns in four cases. We state part (ii): if p ≡ 19 (mod 24),
write p = (4x)^2 + 3y^2 with x, y integers; then s_p = (-1)^{(p-19)/24 + x} (1 + i)(1 + sqrt 3)/2.

Omitted: part (i) (p ≡ 13 mod 24, in terms of the least positive solution of 3x^2 + 1 = p y^2)
appears to fail numerically as printed at p = 397, where the least solution is (23, 2) but
s_p = -i (23 sqrt 3 - 2 sqrt 397)^3 rather than a signed i (23 sqrt 3 - 2 sqrt 397); parts (iii) and
(iv) are sign statements involving the class number h(-p) and are not stated here.

Conventions: the claim is stated for every integer representation p = (4x)^2 + 3y^2 (the sign of
(-1)^x does not depend on the choice); (-1)^{(p-19)/24 + x} is an integer power in ℂ.
-/

namespace OMA.S_mo_338876

/-- s_p = Prod_{k=1}^{(p-1)/2} (e^{2 pi i/12} - e^{2 pi i k^2/p}). -/
noncomputable def s (p : ℕ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 ((p - 1) / 2),
    (Complex.exp (2 * Real.pi * Complex.I / 12) -
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) ^ 2) / (p : ℂ)))

theorem main :
    ∀ p : ℕ, p.Prime → p % 24 = 19 → ∀ x y : ℤ, (p : ℤ) = (4 * x) ^ 2 + 3 * y ^ 2 →
      s p = (-1 : ℂ) ^ ((((p - 19) / 24 : ℕ) : ℤ) + x) * ((1 + Complex.I) * (1 + (Real.sqrt 3 : ℂ)) / 2) := by
  sorry

end OMA.S_mo_338876
