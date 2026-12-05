import Mathlib

/-!
# OEIS A334126: a permutation-type sequence avoiding perfect-power block sums

Source: https://oeis.org/A334126 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) is the smallest positive integer not already in the sequence such that
Sum_{i=k..n} a(i) is not a perfect power for 0 < k < n; start with a(1) = 1 (offset 1, data
1, 2, 3, 7, 5, 6, 17, 12, 8, 10, 4, ...).

Conjecture (from the entry): every number eventually appears.

Formalization notes:
* A perfect power is x^y with y ≥ 2 (A001597). The block sums tested have at least two terms
  of distinct positive integers, so they are at least 3 and the cases x ≤ 1 never matter.
* `terms n` is the list [a(1), ..., a(n+1)]; a new term m is tested against every block ending
  at it, i.e. m plus every nonempty suffix sum of the earlier terms.
* Every number means every positive integer.
-/

namespace OMA.S_oeis_a334126

/-- `s` is a perfect power x^y with y ≥ 2. -/
def IsPerfPow (s : ℕ) : Prop := ∃ x y : ℕ, 2 ≤ y ∧ x ^ y = s

/-- `terms n = [a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let t := terms n
    t ++ [sInf {m : ℕ | 0 < m ∧ m ∉ t ∧ ∀ j, j < t.length → ¬ IsPerfPow (m + (t.drop j).sum)}]

/-- A334126(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- Every positive integer is a term. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a334126
