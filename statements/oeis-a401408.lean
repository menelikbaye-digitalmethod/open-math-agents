import Mathlib

/-!
# OEIS A401408: partial sums of A209661

Source: https://oeis.org/A401408
Credit: @max-otc

Claim: the average value of a(n)/sqrt(n) equals (2 + sqrt 2) / (zeta(1/2, 1/4) - zeta(1/2, 3/4)) = 2.5567...,
where zeta(s, x) is the Hurwitz zeta function. 'Average' is read as the Cesàro mean: (1/N) * sum_{n=1..N} a(n)/sqrt(n) tends to the constant as N tends to infinity.
Conventions: offset 0. A209661(n) = (-1)^A083025(n) for n ≥ 1, where A083025(n) is the number of prime factors of n, counted with multiplicity, that are ≡ 1 mod 4. This is inferred from the stated Dirichlet g.f. and checked against the listed data. a(0) = 0 and a(n) = sum_{m=1..n} A209661(m).
The Hurwitz zeta values are Mathlib's HurwitzZeta.hurwitzZeta (analytic continuation), evaluated at s = 1/2 and cast from ℝ to ℂ for the comparison.
Not stated here: the logarithmic-mean remark under GRH and LI, and the positivity remarks.
-/

namespace OMA.S_oeis_a401408

/-- A209661(n) = (-1)^(number of prime factors of n, with multiplicity, that are ≡ 1 mod 4). -/
def f (n : ℕ) : ℤ := (-1) ^ ((n.primeFactorsList.filter (fun p => p % 4 = 1)).length)

/-- A401408: a(n) = sum_{m=1..n} A209661(m), with a(0) = 0. -/
def a (n : ℕ) : ℤ := ∑ m ∈ Finset.Icc 1 n, f m

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / Real.sqrt n : ℝ) : ℂ))
      Filter.atTop
      (nhds (((2 : ℂ) + (Real.sqrt 2 : ℂ)) /
        (HurwitzZeta.hurwitzZeta (((1 / 4 : ℝ)) : UnitAddCircle) (1 / 2)
          - HurwitzZeta.hurwitzZeta (((3 / 4 : ℝ)) : UnitAddCircle) (1 / 2)))) := by
  sorry

end OMA.S_oeis_a401408
