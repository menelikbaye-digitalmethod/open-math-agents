import Mathlib

/-!
# OEIS A258665: the menage problem with a known mathematician, seat 5 clockwise

Source: https://oeis.org/A258665 (OEIS Foundation, CC BY-SA 4.0).
Credit: @marcusbuffett

Entry A258665, offset 1: a total of n married couples, including a mathematician M and his wife,
are seated at the 2n chairs around a circular table, with no man seated next to his wife. After the
ladies are seated at every other chair, M is the first man allowed to choose one of the remaining
chairs; a(n) is the number of ways of seating the other men, with no man seated next to his wife,
if M chooses the chair that is 5 seats clockwise from his wife's chair.
Data: 0,0,0,1,5,20,116,791,6203,55000,543576,5922813,70518113,910704988,12678282940,189251856883,3015212009143,51067548545968,916175515710896,17355891466436025,346195661281979133,7252651426282955236,159210312386078554436,3654549974493252076175

The conjecture of the entry, as the site states the problem:
Therefore, it is natural to conjecture that
  a(n) ~ e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)),
where (n)_k = n*(n-1)*...*(n-k+1) is the falling factorial.

Formalization notes:
* The sequence is defined by the entry's own FORMULA section (Shevelev and Moses,
  arXiv:1101.5321 and Integers 16 (2016) A72):
  a(n) = Sum_{0<=k<=n-1} (-1)^k*(n-k-1)! * Sum_{max(k-n+3, 0)<=j<=min(k,2)} binomial(4-j, j)*binomial(2*n-k+j-6, k-j).
  This is the same reading as Google DeepMind's AlphaProof Nexus formalization of the sister
  entry A258667 (seat 9), which the OEIS cites as the proof of that entry's identical conjecture.
* Natural-number subtraction is used for max(...,0) in the lower summation limit and for the
  top argument of the second binomial; for n >= 4 every top argument in the summation range is
  nonnegative, so this agrees with the formula. With this definition a(n) for n = 1, 2, ...
  reproduces all listed terms (checked with exact integer arithmetic).
* `a n ~ asym n` is `Asymptotics.IsEquivalent Filter.atTop`, the usual meaning of ~.
* (n-1)_k is `Nat.descFactorial (n - 1) k`. It vanishes for k >= n, where the terms of the
  asymptotic series are undefined, so the series is read as its terms k = 1, ..., n - 1, those with a
  nonzero falling factorial. Real division by 0 in n!/(n-2) only affects n = 2.
-/

namespace OMA.S_oeis_a258665

/-- A258665(n), by the formula of the entry. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * ((n - k - 1).factorial : ℤ) *
    ∑ j ∈ Finset.Icc (k + 3 - n) (min k 2),
      ((Nat.choose (4 - j) j : ℤ) * (Nat.choose (2 * n + j - (k + 6)) (k - j) : ℤ))

/-- The conjectured asymptotic expression e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)). -/
noncomputable def asym (n : ℕ) : ℝ :=
  Real.exp (-2) * ((n.factorial : ℝ) / ((n : ℝ) - 2)) *
    (1 + ∑ k ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ)))

/-- The conjecture of OEIS A258665: a(n) ~ e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)). -/
theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) asym := by
  sorry

end OMA.S_oeis_a258665
