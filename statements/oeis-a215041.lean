import Mathlib

/-!
# OEIS A215041: `n ^ degree / discriminant` for the minimal polynomials of `2 cos(π/n)`

Source: https://oeis.org/A215041
Credit: Sudharsan Rajendiran

A215041(n) = `n ^ δ(n) / Discriminant(C(n, x))`, where `C(n, x)` is the minimal polynomial (over `ℚ`)
of `2 cos(π/n)` and `δ(n)` is its degree (A055034). The entry conjectures, for `n ≥ 2`:
i) `a(2^k) = 2` for `k ≥ 1`;
ii) `a(p^k) = p^((p^(k-1) + 1)/2)` for odd primes `p` and `k ≥ 1`;
iii) otherwise (`n ≥ 2` not a prime power) `a(n) = ∏_{odd primes p ∣ n} p^(δ(n)/(p-1))`.
All three are stated as one conjunction.

Conventions: `C n` is `minpoly ℚ (2 * Real.cos (Real.pi / n))`. Its discriminant is computed, as in
A193681, as the square of the Vandermonde determinant of its complex roots (the roots are listed in
an arbitrary order via `Multiset.toList`; the square does not depend on the order, and the roots are
distinct since `C n` is separable). Values are taken in `ℂ`. In ii) the exponent
`(p^(k-1) + 1)/2` is an exact natural-number quotient since `p` is odd; in iii) the exponent
`δ(n)/(p-1)` is natural-number division, as in the entry (it is exact for all listed terms).
-/

namespace OMA.S_oeis_a215041

/-- `C(n, x)`: the minimal polynomial over `ℚ` of `2 cos(π/n)`. -/
noncomputable def C (n : ℕ) : Polynomial ℚ :=
  minpoly ℚ (2 * Real.cos (Real.pi / n))

/-- `δ(n)`: the degree of `C(n, x)` (A055034). -/
noncomputable def δ (n : ℕ) : ℕ :=
  (C n).natDegree

/-- The complex roots of `C(n, x)`, listed in some order. -/
noncomputable def r (n : ℕ) : Fin (δ n) → ℂ :=
  fun i => ((C n).aroots ℂ).toList.getD i 0

/-- The discriminant of `C(n, x)`: the squared Vandermonde determinant of its roots (A193681). -/
noncomputable def disc (n : ℕ) : ℂ :=
  (Matrix.vandermonde (r n)).det ^ 2

/-- A215041(n) = `n ^ δ(n) / disc(C(n, x))`. -/
noncomputable def a (n : ℕ) : ℂ :=
  (n : ℂ) ^ δ n / disc n

theorem main :
    (∀ k : ℕ, 1 ≤ k → a (2 ^ k) = 2) ∧
    (∀ p k : ℕ, p.Prime → p ≠ 2 → 1 ≤ k →
      a (p ^ k) = ((p ^ ((p ^ (k - 1) + 1) / 2) : ℕ) : ℂ)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n →
      a n = (((n.primeFactors.filter (fun p => p ≠ 2)).prod
        (fun p => p ^ (δ n / (p - 1))) : ℕ) : ℂ)) := by
  sorry

end OMA.S_oeis_a215041
