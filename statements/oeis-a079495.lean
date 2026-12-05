import Mathlib

/-!
# A079495: Numbers k such that the sum of the squares of the digits of k in base 3 is 0 (mod 3)

Source: https://oeis.org/A079495
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Numbers k such that the sum of the squares of the digits of k in base 3 is 0 (mod 3).
Conjecture: In base b, the sum of the squares of the base-b digits of k has asymptotic
density 1/b for each residue class mod b.
-/

namespace OMA.S_oeis_a079495

def digitSqSum (b k : ℕ) : ℕ :=
  ((Nat.digits b k).map (fun d => d ^ 2)).sum

theorem main :
    ∀ b : ℕ, 2 ≤ b → ∀ r : ℕ, r < b →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun k => digitSqSum b k % b = r)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 / (b : ℝ))) := by
  sorry

end OMA.S_oeis_a079495
