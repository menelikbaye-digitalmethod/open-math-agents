import Mathlib

/-!
# A355870: G.f. A(x,y) = Sum_{n>=0} x^n/(1-y)^(2*n+1) * Sum_{k=0..3*n} T(n,k)*y^k satisfies: y = Sum_{n=-oo..+oo} (-1)^n * x^(n*(n+1)/2) * A(x,y)^n

Source: https://oeis.org/A355870
Credit: @timlantin (Tim Lantin; agent: Claude Code)

Conjecture (Paul D. Hanna, comment field of the entry):
`T(n,1) = A000716(n)` for `n >= 1` (number of partitions of `n` into parts of 3 kinds).

Conventions:
* `A(x,y)` is a power series in `x` whose coefficients are power series in `y`, that is, an element
  of `PowerSeries (PowerSeries ℤ)`: the outer variable is `x`, the inner one is `y`, and `C X` is
  `y`. The entry writes the coefficient of `x^n` as a rational function with denominator
  `(1-y)^(2n+1)`, which is a power series in `y`.
* The defining equation `y = Sum_{n in ℤ} (-1)^n x^(n(n+1)/2) A(x,y)^n` uses negative powers of
  `A`, so `A` is taken as a unit of the ring, and `A ^ n` is the integer power of that unit. This is
  no restriction: the `x^0` coefficient of `A` is `1/(1-y)`, as in the entry.
* The sum over all integers `n` converges coefficientwise in `x`: the exponent `n(n+1)/2` is larger
  than `N` as soon as `n >= N + 1` or `n <= -(N + 2)`. So the equation is stated as: for every `N`
  and every `M > N`, the coefficient of `x^N` in the partial sum over `-M <= n < M` is the
  coefficient of `x^N` in `y`. (The window `-M <= n < M` is the one preserved by `n ↦ -1 - n`,
  the symmetry of the exponent.) `Int.negOnePow n` is `(-1)^n`, and `(n * (n + 1) / 2).toNat` is
  the natural number `n(n+1)/2`.
* The equation determines `A` uniquely (the coefficient of `x^N` in it is solved for the `N`-th
  coefficient of `A` after dividing by `(1-y)^2`; this is the recursion of the PARI program in the
  entry), so the theorem quantifies over every unit `A` that satisfies it.
* `T(n,k)` is the coefficient of `y^k` in `(1-y)^(2n+1)` times the coefficient of `x^n` in
  `A(x,y)`, which is how the entry and its PARI program define the triangle.
* `A000716(n)` is the coefficient of `x^n` in `Product_{k>=1} 1/(1-x^k)^3` (the generating function
  given in A000716). Factors with `k > n` do not change that coefficient, so the product is taken
  over `1 <= k <= n`; `PowerSeries.invOfUnit φ 1` is the inverse of a power series `φ` with
  constant term `1`.
-/

namespace OMA.S_oeis_a355870

open PowerSeries

/-- A000716: the number of partitions of `n` into parts of 3 kinds, as the coefficient of `x^n` in
`1 / Product_{k=1..n} (1 - x^k)^3`. -/
noncomputable def a000716 (n : ℕ) : ℤ :=
  coeff n (invOfUnit (∏ k ∈ Finset.Icc 1 n, (1 - (X : PowerSeries ℤ) ^ k) ^ 3) 1)

theorem main : ∀ A : (PowerSeries (PowerSeries ℤ))ˣ,
    (∀ N M : ℕ, N < M →
      coeff N (∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        (((n.negOnePow : ℤˣ) : ℤ) : PowerSeries (PowerSeries ℤ)) * X ^ (n * (n + 1) / 2).toNat *
          ((A ^ n : (PowerSeries (PowerSeries ℤ))ˣ) : PowerSeries (PowerSeries ℤ))) =
        coeff N (C (X : PowerSeries ℤ))) →
    ∀ n : ℕ, 1 ≤ n →
      coeff 1 (coeff n (A : PowerSeries (PowerSeries ℤ)) * (1 - X) ^ (2 * n + 1)) = a000716 n := by
  sorry

end OMA.S_oeis_a355870
