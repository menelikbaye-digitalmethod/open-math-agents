import Mathlib

/-!
# Sum of the coefficients in the Satake power expansion

Shenghao Hua, Bingrong Huang, and Liangxun Li, *Joint value distribution of
Hecke–Maass forms*, the coefficient-sum identity in the proof of Lemma 4.4.
https://arxiv.org/abs/2405.00996

The paper sums D_{k,l} over 0 ≤ l ≤ k with l congruent to k modulo two.
Setting l = k − 2j gives j from zero through floor(k/2). The sum is the
central binomial coefficient written as a factorial quotient.
-/

namespace OMA.S_arxiv_2405_00996

open scoped BigOperators

def satakeCoeff (k j : ℕ) : ℚ :=
  (k.factorial : ℚ) * (k - 2 * j + 1 : ℕ) /
    (((k - j + 1).factorial : ℚ) * (j.factorial : ℚ))

theorem main : ∀ k : ℕ,
    (∑ j ∈ Finset.range (k / 2 + 1), satakeCoeff k j) =
      (k.factorial : ℚ) /
        ((((k + 1) / 2).factorial : ℚ) * ((k / 2).factorial : ℚ)) := by
  sorry

end OMA.S_arxiv_2405_00996
