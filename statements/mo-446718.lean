import Mathlib

/-!
# Ratio of the number of solutions to unit fraction equations with shifted prime and natural denominators

Source: https://mathoverflow.net/questions/446718
Credit: @bry789123-star

The post recalls the conjecture that every rational `r > 0` is a sum `∑ 1/(p-1)` over a finite
set of primes, and then states as well known that, when the denominators may be any natural
numbers, such a representation (an Egyptian fraction) exists for every rational number.
Stated here: every rational `r > 0` is the sum of `1/n` over a finite set of positive integers.
The post's own question (the ratio `e(n)/s(n)` of the numbers of solutions) is not stated.
-/

namespace OMA.S_mo_446718

theorem main : ∀ r : ℚ, 0 < r →
    ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧ r = ∑ n ∈ S, 1 / (n : ℚ) := by
  sorry

end OMA.S_mo_446718
