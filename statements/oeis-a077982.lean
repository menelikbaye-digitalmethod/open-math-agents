import Mathlib

/-!
# A077982: Min(P in Partitions(n), Sum(k in P, d(k))) where d(k) = number of divisors of k (A000005).

Source: https://oeis.org/A077982
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Goldbach's conjecture implies a(n) <= 4 for n even and a(n) <= 5 for n odd.
-/

namespace OMA.S_oeis_a077982

/-- Minimum over all integer partitions `P` of `n` of `∑ k ∈ P, d(k)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { s : ℕ | ∃ P : Nat.Partition n, s = (P.parts.map (fun k => (Nat.divisors k).card)).sum }

theorem main :
    (∀ n : ℕ, Even n → a n ≤ 4) ∧ (∀ n : ℕ, Odd n → a n ≤ 5) := by sorry

end OMA.S_oeis_a077982
