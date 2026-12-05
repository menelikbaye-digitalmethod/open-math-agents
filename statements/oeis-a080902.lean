import Mathlib

/-!
# A080902: a(1)=1, a(n)=a(n-1)+2 if (n and n+3 are in the sequence), else a(n-1)+3

Source: https://oeis.org/A080902
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

a(1) = 1, a(n) = a(n-1) + 2 if (n and n+3 are in the sequence), a(n) = a(n-1) + 3 otherwise.
Conjectured to be asymptotic to r*n, where r is the largest root of q^2 - 3*q + 3/4 = 0,
i.e., r = (3 + sqrt(6)) / 2.
-/

namespace OMA.S_oeis_a080902

open Classical in
def IsA080902 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧
  ∀ n : ℕ, 2 ≤ n →
    a n = a (n - 1) +
      if (∃ i : ℕ, 1 ≤ i ∧ a i = n) ∧ (∃ j : ℕ, 1 ≤ j ∧ a j = n + 3) then 2 else 3

theorem main :
    ∀ a : ℕ → ℕ, IsA080902 a →
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop
        (nhds ((3 + Real.sqrt 6) / 2)) := by
  sorry

end OMA.S_oeis_a080902
