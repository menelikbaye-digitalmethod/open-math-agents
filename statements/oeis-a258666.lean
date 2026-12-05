import Mathlib

/-!
# OEIS A258666: the menage problem with a known mathematician, seat 7 clockwise

Source: https://oeis.org/A258666 (OEIS Foundation, CC BY-SA 4.0).
Credit: @marcusbuffett

Entry A258666, offset 1: a total of n married couples, including a mathematician M and his wife,
are seated at the 2n chairs around a circular table, with no man seated next to his wife. After the
ladies are seated at every other chair, M is the first man allowed to choose one of the remaining
chairs; a(n) is the number of ways of seating the other men, with no man seated next to his wife,
if M chooses the chair that is 7 seats clockwise from his wife's chair.
Data: 0,0,0,0,4,20,117,791,6204,55004,543595,5922925,70518884,910711076,12678337153,189252394275,3015217877068,51067618521276,916176420499159,17355904074255065,346195849623668420,7252654428822549364,159210363264445218829,3654550887654460566191

The conjecture of the entry, as the site states the problem:
Therefore, it is natural to conjecture that
  a(n) ~ e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)),
where (n)_k = n*(n-1)*...*(n-k+1) is the falling factorial.

Formalization notes:
* The sequence is defined by the entry's own FORMULA section (Shevelev and Moses,
  arXiv:1101.5321 and Integers 16 (2016) A72):
  a(n)=0 for n <= 4; for n >= 5, a(n) = Sum_{k=0..n-1} (-1)^k*(n-k-1)! Sum_{j=max(k-n+4, 0)..min(k,3)} binomial(6-j, j)*binomial(2*n-k+j-8, k-j).
  This is the same reading as Google DeepMind's AlphaProof Nexus formalization of the sister
  entry A258667 (seat 9), which the OEIS cites as the proof of that entry's identical conjecture.
  The formula section sets a(n) = 0 for n <= 4; `a` does the same.
* Natural-number subtraction is used for max(...,0) in the lower summation limit and for the
  top argument of the second binomial; for n >= 5 every top argument in the summation range is
  nonnegative, so this agrees with the formula. With this definition a(n) for n = 1, 2, ...
  reproduces all listed terms (checked with exact integer arithmetic).
* `a n ~ asym n` is `Asymptotics.IsEquivalent Filter.atTop`, the usual meaning of ~.
* (n-1)_k is `Nat.descFactorial (n - 1) k`. It vanishes for k >= n, where the terms of the
  asymptotic series are undefined, so the series is read as its terms k = 1, ..., n - 1, those with a
  nonzero falling factorial. Real division by 0 in n!/(n-2) only affects n = 2.
-/

namespace OMA.S_oeis_a258666

/-- A258666(n), by the formula of the entry. -/
def a (n : ℕ) : ℤ :=
  if n ≤ 4 then 0 else
  ∑ k ∈ Finset.range n, (-1) ^ k * ((n - k - 1).factorial : ℤ) *
      ∑ j ∈ Finset.Icc (k + 4 - n) (min k 3),
        ((Nat.choose (6 - j) j : ℤ) * (Nat.choose (2 * n + j - (k + 8)) (k - j) : ℤ))

/-- The conjectured asymptotic expression e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)). -/
noncomputable def asym (n : ℕ) : ℝ :=
  Real.exp (-2) * ((n.factorial : ℝ) / ((n : ℝ) - 2)) *
    (1 + ∑ k ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ)))

/-- The conjecture of OEIS A258666: a(n) ~ e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)). -/
theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) asym := by
  sorry

end OMA.S_oeis_a258666
