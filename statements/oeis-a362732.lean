import Mathlib

/-!
# OEIS A362732: cubic supercongruences for the first exponential transform

Source: https://oeis.org/A362732
Credit: @sarveshkapre

Let `b(n) = (3n)!/(n!)^3` and `E(x) = exp(Σ_{j≥1} b(j)x^j/j)`.
The sequence is `a(n) = [x^n] E(x)^n`. The conjecture asks for
`a(n p^r) ≡ a(n p^(r-1)) mod p^(3r)` for prime `p ≥ 3` and positive
`n, r`. The congruence says the difference is an integer multiple of
`p^(3r)`.

Blanco Gómez established the cases `p ≥ 5` in
https://doi.org/10.5281/zenodo.23433600 and identified `p = 3` as open.
-/

namespace OMA.S_oeis_a362732

open PowerSeries

/-- The multinomial coefficients of OEIS A006480. -/
def central (n : ℕ) : ℚ :=
  ((3 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 3)

/-- The formal logarithm with zero constant coefficient. -/
def logarithm : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else central n / (n : ℚ)

/-- The diagonal coefficient from the OEIS definition. -/
noncomputable def seq (n : ℕ) : ℚ :=
  coeff n (((exp ℚ).subst logarithm) ^ n)

theorem main : ∀ p n r : ℕ, p.Prime → 3 ≤ p → 0 < n → 0 < r →
    ∃ m : ℤ, seq (n * p ^ r) - seq (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * (m : ℚ) := by
  sorry

end OMA.S_oeis_a362732
