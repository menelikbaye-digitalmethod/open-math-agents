import Mathlib

/-!
# A301424: Sums of positive coefficients of generalized Chebyshev polynomials of the first kind, for a family of 7 data.

Source: https://oeis.org/A301424
Credit: @timlantin

## Problem Statement
FORMULA field of the entry (G. G. Wojnar, Mar 20 2018):

  G.f.: (-x*(x+1)^6+1)/(x^2*(x^6+6*x^5+14*x^4+14*x^3-14*x-14)-8*x+1); this denominator equals
  (1-x)*(2-(1+x)^7) (conjectured).

## Definition of the sequence
The entry's COMMENTS (with the extended comment in A301417, to which it refers) define `a(k)`:
given data `x(1), ..., x(m)` (here `m = 7`), let `S_k = Sum x(i)^k` be the power sums and `s_j` the
elementary symmetric polynomials. The Girard-Waring formulae give
`S_k = Sum_J a(J,k) * Product_{j in J} s_j`, the sum over the integer partitions `J` of `k`.
With the mean powers `T_k = S_k / m` and the mean symmetric polynomials `t_j = s_j / binomial(m,j)`
this becomes `T_k = Sum_J b(J,k,m) * Product_{j in J} t_j`, and `a(k)` is the sum of those
coefficients `b(J,k,m)` that are positive.

A partition `J` of `k` is encoded by its multiplicity vector `μ : Fin m → ℕ`, where `μ i` is the
number of parts equal to `i + 1`, i.e. the exponent of `t_(i+1)` in the monomial; so
`weight μ = Sum (i+1) * μ i = k`, and `count μ = Sum μ i` is the number of parts. Only parts
`j ≤ m` occur, since `s_j = 0` for `j > m` (and `t_j` is then undefined). The Girard-Waring formula
(equation (2) of Wojnar, Wojnar and Brin, arXiv:1706.08381) is

  `S_k = Sum_μ k * (-1)^(k + r) * (r-1)! / (Product μ_i!) * Product s_(i+1)^(μ i)`,   `r = count μ`,

so that, substituting `s_j = binomial(m,j) * t_j` and dividing by `m`,

  `b(μ,k,m) = (k/m) * (-1)^(k + r) * (r-1)! / (Product μ_i!) * Product binomial(m,i+1)^(μ i)`.

This is `meanCoeff m k μ`. Distinct `μ` are distinct monomials in the algebraically independent
`t_1, ..., t_m`, so each coefficient is counted once and positivity is tested monomial by monomial.
`monomials m k` is the finite set of all `μ` of weight `k` (every such `μ` has all entries `≤ k`).

## Conventions
* Offset 1: `a(1) = 1, a(2) = 7, a(3) = 64, ...`. The printed g.f. has constant term `1`, so it is the
  series `Sum_{n ≥ 0} a(n+1) x^n` (its expansion `1 + 7 x + 64 x^2 + ...` is the DATA from `a(1)` on).
  That is the series `PowerSeries.mk fun n => a 7 (n + 1)` below.
* The denominator has constant term `1`, hence is invertible in `ℚ⟦X⟧`; `G = N / D` is stated in the
  equivalent division-free form `G * D = N`, with `N` and `D` exactly as printed.
* The parenthetical `(conjectured)` can be read as qualifying the whole line or only the remark on the
  denominator, so both are stated: the g.f. with the denominator as printed, and the equality of
  that denominator with `(1-x)*(2-(1+x)^7)`.
* The definitions are written for a general number `m` of data and used at `m = 7`.
-/

namespace OMA.S_oeis_a301424

open PowerSeries

/-- The number of parts of the partition with multiplicity vector `μ` (the degree of the monomial
`Product t_(i+1)^(μ i)`). -/
def count {m : ℕ} (μ : Fin m → ℕ) : ℕ := ∑ i, μ i

/-- The size of the partition with multiplicity vector `μ`: `μ i` parts equal to `i + 1`. -/
def weight {m : ℕ} (μ : Fin m → ℕ) : ℕ := ∑ i, (i.val + 1) * μ i

/-- The coefficient `b(μ,k,m)` of `Product t_(i+1)^(μ i)` in the Girard-Waring expression of the mean
`k`-th power of `m` data in terms of their mean elementary symmetric polynomials. -/
def meanCoeff (m k : ℕ) (μ : Fin m → ℕ) : ℚ :=
  (k : ℚ) / (m : ℚ) * (-1) ^ (k + count μ) *
    (((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ)) *
      ∏ i, ((m.choose (i.val + 1) : ℕ) : ℚ) ^ μ i

/-- All multiplicity vectors of weight `k`, i.e. all partitions of `k` into parts `≤ m`. -/
def monomials (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (k + 1)).filter fun μ => weight μ = k

/-- `a m k`: the sum of the positive coefficients of the `k`-th mean Girard-Waring polynomial for a
family of `m` data. A301424 is `k ↦ a 7 k` for `k ≥ 1`. -/
def a (m k : ℕ) : ℚ :=
  ∑ μ ∈ (monomials m k).filter (fun μ => 0 < meanCoeff m k μ), meanCoeff m k μ

theorem main :
    (PowerSeries.mk (fun n => a 7 (n + 1)) : ℚ⟦X⟧) *
        (X ^ 2 * (X ^ 6 + 6 * X ^ 5 + 14 * X ^ 4 + 14 * X ^ 3 - 14 * X - 14) - 8 * X + 1) =
      -X * (X + 1) ^ 6 + 1 ∧
    (X ^ 2 * (X ^ 6 + 6 * X ^ 5 + 14 * X ^ 4 + 14 * X ^ 3 - 14 * X - 14) - 8 * X + 1 : ℚ⟦X⟧) =
      (1 - X) * (2 - (1 + X) ^ 7) := by
  sorry

end OMA.S_oeis_a301424
