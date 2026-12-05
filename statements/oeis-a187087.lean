import Mathlib

/-!
# A187087: Positive squares in the order of their appearance in A048050

Source: https://oeis.org/A187087
Author of the entry: Zak Seidov, Mar 04 2011.

Conjecture (from the entry, %C line): "It appears that 17^2 is the first odd square not in
A048050."

A048050 is Chowla's function: the sum of the divisors of n except 1 and n (offset 1,
with A048050(1) = 0 and A048050(p) = 0 for p prime).

Formalization notes.
* `chowla n` is A048050(n): the sum of the divisors d of n with 1 < d < n. For n = 1 and
  for n prime this set is empty and the value is 0, as in the entry's Magma program.
* "17^2 is in A048050" means that 17^2 is a value `chowla n` for some n ≥ 1; `chowla 0 = 0`,
  so letting n range over all naturals changes nothing.
* "17^2 is the first odd square not in A048050" is read for the odd squares k^2 with k > 1:
  the square 1 = 1^2 is never a value of Chowla's function (any n with a divisor strictly
  between 1 and n has Chowla value at least 2), and the sequence's own data and programs
  only consider squares that occur, so the entry clearly speaks of 3^2, 5^2, ..., 15^2.
  The conjecture is then the conjunction: every odd square k^2 with 1 < k < 17 is a value,
  and 17^2 = 289 is not a value.
-/

namespace OMA.S_oeis_a187087

/-- A048050(n): Chowla's function, the sum of the divisors d of n with 1 < d < n. -/
def chowla (n : ℕ) : ℕ :=
  ((Nat.divisors n).filter (fun d => 1 < d ∧ d < n)).sum id

theorem main :
    (∀ k : ℕ, Odd k → 1 < k → k < 17 → ∃ n : ℕ, 0 < n ∧ chowla n = k ^ 2) ∧
    (∀ n : ℕ, 0 < n → chowla n ≠ 17 ^ 2) := by
  sorry

end OMA.S_oeis_a187087
