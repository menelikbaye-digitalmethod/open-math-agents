import Mathlib

/-!
# Squares with digit sum 9

Source: https://mathoverflow.net/questions/461569
Credit: @jarrettbranch

Let `f(n)` be the decimal digit sum of `n`. The question: *Are there any n > 375501 in solutions to
the equation f(n^2) = 9, except n = 10k, n = 10^a + 10^b + 1, n = 5·10^a + 1 or n = 10^a + 5?
(k, a, b are integers, k > 0, a ≥ b ≥ 0) or can it be proved that there are only limited nontrivial
n such f(n^2) = 9?* (The further questions for other values `m` of `f(n^2)` are not formalized.)

Conventions:
* `main` states that there are none: every `n > 375501` with `f(n^2) = 9` has one of the four listed
  forms. (A search to `3·10^6` finds 17 non-trivial solutions, the largest `375501`.)
-/

namespace OMA.S_mo_461569

/-- The question of mo-461569, in the negative: beyond `375501` only the trivial families occur. -/
theorem main : ∀ n : ℕ, 375501 < n → (Nat.digits 10 (n ^ 2)).sum = 9 →
    (∃ k, 0 < k ∧ n = 10 * k) ∨ (∃ a b, b ≤ a ∧ n = 10 ^ a + 10 ^ b + 1) ∨
      (∃ a, n = 5 * 10 ^ a + 1) ∨ (∃ a, n = 10 ^ a + 5) := by
  sorry

end OMA.S_mo_461569
