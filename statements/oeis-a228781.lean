import Mathlib

/-!
# OEIS A228781: minimal polynomials of S2(2k+1) for the regular (2k+1)-gon

Source: https://oeis.org/A228781
Credit: Sudharsan Rajendiran

Row `k` of A228781 lists the coefficients of the minimal polynomial `p(2k+1, x)` of the algebraic
number `S2(2k+1)`, the square of the sum of the distinct length ratios side/radius and
diagonal/radius of a regular `(2k+1)`-gon inscribed in a circle. Seppo Mustonen conjectured,
rewritten in the entry for odd primes: `p(prime(j), x) = Sum_{i=0..imax} (-1)^(imax - i) *
binomial(prime(j), 2i+1) * x^i` with `imax = (prime(j)-1)/2` (e.g. `p(5, x) = 5 - 10x + x^2`). We
state: for every odd prime `p`, the minimal polynomial of `S2(p)` over `ℚ` is that polynomial.

Conventions: in a regular `n`-gon (`n` odd) inscribed in a circle of radius `1`, the distinct
side and diagonal lengths are `2 sin(kπ/n)` for `k = 1..(n-1)/2`, so
`S2(n) = (Σ_{k=1..(n-1)/2} 2 sin(kπ/n))^2`, a real number; its minimal polynomial is taken over
`ℚ` (monic, as in the entry). The sign exponent `(-1)^(imax - i)` is the one matching the entry's
example `p(5, x)` and the data.
-/

namespace OMA.S_oeis_a228781

open Polynomial

/-- `S2(n)`: the square of the sum of the distinct chord lengths of the regular `n`-gon
inscribed in the unit circle (for odd `n`). -/
noncomputable def S2 (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 ((n - 1) / 2), 2 * Real.sin (k * Real.pi / n)) ^ 2

/-- Mustonen's polynomial `Σ_{i=0..(p-1)/2} (-1)^((p-1)/2 - i) binomial(p, 2i+1) x^i`. -/
noncomputable def mustonen (p : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
    C ((-1 : ℚ) ^ ((p - 1) / 2 - i) * (p.choose (2 * i + 1) : ℚ)) * X ^ i

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → minpoly ℚ (S2 p) = mustonen p := by
  sorry

end OMA.S_oeis_a228781
