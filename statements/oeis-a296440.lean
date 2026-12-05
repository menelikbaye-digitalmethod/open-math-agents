import Mathlib

/-!
# OEIS A296440: the sequence is infinite

Source: https://oeis.org/A296440
Credit: @max-otc

Conjecture: the sequence a(1)=2, a(2)=a(3)=3, a(4)=4, a(5)=a(6)=6,
a(n) = a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)) for n > 6 is infinite,
i.e. the recurrence never refers to an index outside 1..n-1.
Conventions: offset 1. Since the sequence is determined uniquely by the recurrence,
'infinite' is stated as the existence of a total function a : ℕ → ℕ satisfying the
initial values and the recurrence, where for every n > 6 and k = 1,2,3 we require
1 ≤ a(n-k) < n, so that the index n - a(n-k) lies in 1..n-1 (no truncated subtraction).
-/

namespace OMA.S_oeis_a296440

/-- The sequence never terminates: there is a total sequence obeying the initial values and
the recurrence with all referenced indices valid. -/
theorem main :
    ∃ a : ℕ → ℕ, a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 6 ∧ a 6 = 6 ∧
      ∀ n, 6 < n →
        (1 ≤ a (n - 1) ∧ a (n - 1) < n) ∧
        (1 ≤ a (n - 2) ∧ a (n - 2) < n) ∧
        (1 ≤ a (n - 3) ∧ a (n - 3) < n) ∧
        a n = a (n - a (n - 1)) + a (n - a (n - 2)) + a (n - a (n - 3)) := by
  sorry

end OMA.S_oeis_a296440
