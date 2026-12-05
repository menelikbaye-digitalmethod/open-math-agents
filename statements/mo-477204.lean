import Mathlib

/-!
# Dirichlet generating series for the denominators in A375568

Source: https://mathoverflow.net/questions/477204
Zero-denominator convention: https://oeis.org/A375568
Credit: @aryamthecodebreaker

We read the question as asking whether the ordinary Dirichlet series of
the stated denominators has a half-plane of absolute convergence.
The two comparison sequences in the post motivate the question.
-/

open scoped BigOperators

namespace OMA.S_mo_477204

/-- A006571. Factors indexed above n have no effect on the coefficient at n. -/
noncomputable def etaCoeff (n : ℕ) : ℤ :=
  let X : PowerSeries ℤ := PowerSeries.X
  PowerSeries.coeff n
    (X * ∏ k ∈ Finset.Icc 1 n, (1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2)

/-- The Dirichlet inverse of Euler's totient function, A023900. -/
def totientInverse (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)

def curvePolynomial (x y : ℤ) : ℤ := x ^ 3 - x ^ 2 - y ^ 2 - y

/-- A366450, with the Iverson bracket evaluated by selecting the gcd. -/
def weightedSum (n : ℕ) : ℚ :=
  (∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
    (totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ)) : ℚ)) / (n : ℚ)

/-- A375568 uses denominator one when the divisor A366450 vanishes. -/
noncomputable def denominator (n : ℕ) : ℕ :=
  if weightedSum n = 0 then 1 else ((etaCoeff n : ℚ) / weightedSum n).den

theorem main :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      LSeriesSummable (fun n : ℕ => (denominator n : ℂ)) s := by
  sorry

end OMA.S_mo_477204
