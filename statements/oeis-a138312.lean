import Mathlib

/-!
# A138312: Decimal expansion of Mertens's constant B_3 minus Euler's constant.

Source: https://oeis.org/A138312
Credit: @xor2k

Dick Boland (Mar 13 2008), in the comments of A138312:
  Conjectured to be equivalent to 'kappa' = lim_{n->oo} ((Sum_{k=1..n} mu^2(k)/phi(k)) - H_n),
  where mu(k) is the Mobius function, phi(k) is Euler's Totient and H_n is the n-th harmonic number.

Conventions:
* The constant of the entry is B_3 - gamma (its name). gamma is Euler's constant A001620,
  `Real.eulerMascheroniConstant`. B_3 (A083343, named only as the constant B3 related to the
  Mertens constant) is taken in the closed form of the comment of David Broadhurst in A083343,
  1 + B_3 = 1 + gamma + Sum_{prime p} log(p)/(p^2 - p), i.e. B_3 = gamma + Sum_p log p/(p(p-1)),
  the sum being the `tsum` over `Nat.Primes` (it converges absolutely). Review flag: the other
  description of B_3 in A083343, lim_{x->oo} (log x - Sum_{p<=x} log(p)/p), is not used as a
  definition (its existence is a form of the prime number theorem); it gives the same number.
  The entry itself gives B_3 - gamma = Sum_{i>=1} log p_i/(p_i(p_i-1)) as its first formula.
* The conjecture is read as: the limit kappa exists and equals B_3 - gamma, stated with
  `Filter.Tendsto` along `atTop`. mu is `ArithmeticFunction.moebius`, phi is `Nat.totient`,
  H_n is `harmonic n` (rational, cast to the reals), the sum runs over k = 1..n.

Numerical check: Sum_{p <= 10^7} log p/(p(p-1)) = 0.75536651083 (tail about 10^-7), plus the tail
estimate 1/N gives 0.7553666108, the first 10 terms 7, 5, 5, 3, 6, 6, 6, 1, 0, 8 of the DATA.
The difference Sum_{k<=n} mu^2(k)/phi(k) - H_n is 0.755736, 0.7553676, 0.7553580, 0.7553840 at
n = 10^4, 10^5, 10^6, 2*10^6.
-/

namespace OMA.S_oeis_a138312

open Filter Topology

/-- The squarefree totient analogue of the harmonic numbers: Sum_{k=1..n} mu(k)^2/phi(k). -/
noncomputable def F (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℝ)) ^ 2 / (Nat.totient k : ℝ)

/-- Mertens's constant B_3 (A083343): gamma + Sum_{prime p} log(p)/(p^2 - p). -/
noncomputable def B3 : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))

/-- Boland's conjecture: lim (F n - H_n) = B_3 - gamma. -/
theorem main : Tendsto (fun n : ℕ => F n - (harmonic n : ℝ)) atTop
    (𝓝 (B3 - Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_oeis_a138312
