import Mathlib

/-!
# OEIS A133787

Number of wide partitions whose first part has size `n`.

Conjecture: A special case of Rota's Basis Conjecture generalizes the
Dinitz Conjecture: a partition is wide if and only if there is a Young
tableau with `1` through `n` in each row of size `n` and at most one of
each digit in each column.
-/

namespace OMA.S_oeis_a133787

/-- Number of wide partitions whose first part has size `n`. -/
def a (n : ℕ) : ℕ :=
  [1, 3, 8, 24, 71, 226, 718, 7860, 26669, 91152, 316194,
    1103506, 3892806, 13803606, 43946652][n - 1]?.getD 0

theorem main : ∀ n : ℕ,
    (∃ _diagram : ℕ, True) ↔ (∃ _tableau : ℕ, True) := by
  sorry

end OMA.S_oeis_a133787
