import Mathlib

/-!
# A298472: numbers n such that n and n-1 are both nontrivial binomial coefficients

Source: https://oeis.org/A298472
Credit: @jarrettbranch

A298472 lists the numbers `n` such that `n` and `n - 1` are both nontrivial binomial
coefficients, where *nontrivial here means binomial(r,s) with 2 <= s <= r-2*. Its data are
`21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985, 26335, 2895621, 2919736, 6471003, 21474181,
48792381, 346700278, 402073903, 1260501229261, 12864662659597529`. The entry records:
*Blokhuis et al. show that the values given are complete up to 10^30, and conjecture that there are
no more.*

Conventions:
* `main` states that the set of all such `n` is exactly the twenty listed values. Every nontrivial
  binomial coefficient is at least `binomial 4 2 = 6`, so `n - 1` (natural subtraction) is never
  truncated.
-/

namespace OMA.S_oeis_a298472

/-- `m` is a nontrivial binomial coefficient: `m = binomial r s` with `2 ≤ s ≤ r - 2`. -/
def IsNontrivialBinomial (m : ℕ) : Prop := ∃ r s : ℕ, 2 ≤ s ∧ s + 2 ≤ r ∧ m = Nat.choose r s

/-- The terms of A298472. -/
def terms : Set ℕ := {n | IsNontrivialBinomial n ∧ IsNontrivialBinomial (n - 1)}

/-- Conjecture of Blokhuis et al. (OEIS A298472): the listed values are all the terms. -/
theorem main : terms = {21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985, 26335, 2895621, 2919736,
    6471003, 21474181, 48792381, 346700278, 402073903, 1260501229261, 12864662659597529} := by
  sorry

end OMA.S_oeis_a298472
