import Mathlib

/-!
# A232624: the leading term of (MPR2(2n,x) - MPR2(n,x))/2 for odd n

Source: https://oeis.org/A232624
Credit: @marcusbuffett

A232624 is the coefficient array `a(n,j)` of `MPR2(n,x)`, the minimal polynomial over `ℚ` of
`2 cos(2π/n)`.

Conjecture (Jianing Song, 2019): for odd `n > 1`, the term of highest degree of
`(MPR2(2n,x) - MPR2(n,x))/2` is `(-1)^omega(n) * x^(phi(n)/2 - n/rad(n))`. If this is true, then
for odd `n > 1`, `a(n, phi(n)/2 - k) = a(2n, phi(n)/2 - k) = 0` for `k = 1, 3, ..., n/rad(n) - 2`,
`a(n, phi(n)/2 - n/rad(n)) = -(-1)^omega(n)` and `a(2n, phi(n)/2 - n/rad(n)) = (-1)^omega(n)`.

The statement asserts the conjecture together with these stated consequences; `omega` is the
number of distinct prime factors and `rad` the radical.
-/

namespace OMA.S_oeis_a232624

/-- The monic minimal polynomial over `ℚ` of `2 cos(2π/n)`. -/
noncomputable def MPR2 (n : ℕ) : Polynomial ℚ :=
  minpoly ℚ ((2 : ℝ) * Real.cos (2 * Real.pi / (n : ℝ)))

/-- The coefficient array `a(n,j)`. -/
noncomputable def a (n j : ℕ) : ℚ := (MPR2 n).coeff j

theorem main :
    ∀ n : ℕ, Odd n → 1 < n →
      let d : ℕ := n.totient / 2
      let m : ℕ := n / UniqueFactorizationMonoid.radical n
      let ε : ℚ := (-1 : ℚ) ^ ArithmeticFunction.cardDistinctFactors n
      let F : Polynomial ℚ := (1 / 2 : ℚ) • (MPR2 (2 * n) - MPR2 n)
      F ≠ 0 ∧
        F.natDegree = d - m ∧
        F.leadingCoeff = ε ∧
        (∀ k : ℕ, Odd k → k < m → a n (d - k) = 0 ∧ a (2 * n) (d - k) = 0) ∧
        a n (d - m) = -ε ∧ a (2 * n) (d - m) = ε := by
  sorry

end OMA.S_oeis_a232624
