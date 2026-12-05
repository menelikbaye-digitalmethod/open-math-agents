import Mathlib

namespace OMA.S_mo_247591

open PowerSeries

/-- Computing higher dimensional intersection numbers for complete intersections of projective space.
Source: https://mathoverflow.net/questions/247591

This uses the hyperplane polynomial calculus for the Chow groups. The formal
variable is the hyperplane class (restricted to `B` on the Segre side).
The normal bundle of the transverse complete intersection is the sum of the
restrictions of the two divisor line bundles, so its total Chern class is
`(1 + d H)^2`. Its total Segre class is the multiplicative inverse of this
class. For the pushforward to projective space one multiplies by the two
hypersurface classes `d H`, by the projection formula. The ambient degree is
the coefficient of `H^n`, since `deg(H^n) = 1`. Power series implement this
calculus without truncation; only the indicated coefficients are used. -/
theorem main : ∀ (n d : ℕ) (S : PowerSeries ℤ),
    (1 + C (d : ℤ) * X)^2 * S = 1 →
    ∀ i : ℕ, 2 < i → i ≤ n →
      coeff n ((C (d : ℤ) * X)^2 * X^(n-i) *
        (C (coeff (i-2) S) * X^(i-2))) =
      (-1 : ℤ)^(i-2) * ((i : ℤ)-1) * (d : ℤ)^i := by
  sorry

end OMA.S_mo_247591
