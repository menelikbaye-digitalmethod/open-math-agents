import Mathlib

/-!
# OEIS A308605: number of distinct subset sums of the divisors of n

Source: https://oeis.org/A308605
Credit: Sudharsan Rajendiran

A308605(n) is the number of distinct subset sums of the subsets of the set of divisors of `n`,
where `0` (the sum of the empty subset) is included in the count. The entry conjectures that when
the terms are sorted and duplicates deleted, a supersequence of A030058 is obtained, where A030058
is the result of the same operation applied to A030057 (the least number that is not a sum of
distinct divisors of `n`). Equivalently: every value of A030057 is a value of A308605.

Conventions: offsets are 1 for both sequences; the subset sums of `n` form the finset
`n.divisors.powerset.image (fun s => ∑ d ∈ s, d)`. A030057(n) is the least natural number not in
this finset (this is positive since `0` is the empty sum). We state: for every `n ≥ 1` there is
`m ≥ 1` with `A308605(m) = A030057(n)`.
-/

namespace OMA.S_oeis_a308605

/-- The set of all sums of subsets of the divisors of `n` (including the empty sum `0`). -/
def subsetSums (n : ℕ) : Finset ℕ :=
  n.divisors.powerset.image fun s => ∑ d ∈ s, d

/-- A308605(n): the number of distinct subset sums of the divisors of `n`, counting `0`. -/
def A308605 (n : ℕ) : ℕ :=
  (subsetSums n).card

/-- A030057(n): the least number that is not a sum of distinct divisors of `n`. -/
noncomputable def A030057 (n : ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ subsetSums n}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ A308605 m = A030057 n := by
  sorry

end OMA.S_oeis_a308605
