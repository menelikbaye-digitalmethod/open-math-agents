import Mathlib

/-!
# A081545: Smallest prime which is 1 more than the product of n distinct composite numbers

Source: https://oeis.org/A081545
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: Let `a(k)` be the smallest prime of the form `1 + ∏_{x ∈ S} x` where `S` is a
set of `k` distinct composite numbers, and let `c(i)` be the `i`-th composite number
(A002808). Then `a(k) ~ c(1) * c(2) * ... * c(k)` as `k → ∞`.
-/

namespace OMA.S_oeis_a081545

open Filter Topology

/-- A natural number is composite if it is at least 4 and not prime. -/
def IsComposite (m : ℕ) : Prop :=
  4 ≤ m ∧ ¬ Nat.Prime m

/-- The smallest prime that is `1` more than the product of `k` distinct composite numbers. -/
noncomputable def a (k : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ ∃ S : Finset ℕ, S.card = k ∧
    (∀ x ∈ S, IsComposite x) ∧ p = 1 + ∏ x ∈ S, x}

/-- The product of the first `k` composite numbers. -/
noncomputable def compProd (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth IsComposite i

theorem main :
    Tendsto (fun k : ℕ => (a k : ℝ) / (compProd k : ℝ)) atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a081545
