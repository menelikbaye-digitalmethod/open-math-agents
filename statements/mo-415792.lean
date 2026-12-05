import Mathlib

/-!
# Power law correction factor in tree enumeration via naive division

Source: https://mathoverflow.net/questions/415792
Credit: @zarnab222-dev

The source compares Otter's count of unlabeled trees, approximately C alpha^n n^{-5/2}, with the naive
count n^{n-2}/n! (Cayley's formula divided by n!), stating: by Stirling's approximation,
n^{n-2}/n! is approximately (1/sqrt(2 pi)) e^n n^{-5/2}, and asks why the factor n^{-5/2} agrees.
This states that approximation as an asymptotic equivalence as n tends to infinity (the ratio of the
two sides tends to 1): n^{n-2}/n! is asymptotically equivalent to (1/sqrt(2 pi)) e^n n^{-5/2}.
Conventions: n is a natural number, n^{n-2} is a natural power of the real number n (the truncation
of n - 2 at n < 2 is irrelevant for the limit), n^{-5/2} is a real power, e^n is Real.exp n.
-/

namespace OMA.S_mo_415792

theorem main : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (n : ℝ) ^ (n - 2) / (n.factorial : ℝ))
    (fun n : ℕ => 1 / Real.sqrt (2 * Real.pi) * Real.exp n * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
  sorry

end OMA.S_mo_415792
