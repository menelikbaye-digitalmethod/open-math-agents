import Mathlib

/-!
# Square-root growth of the nested recurrence

Source: https://oeis.org/A399998
Conjecture: Rok Cestnik

The index bound expresses that each source index is nonnegative
before taking the difference. The limit states the conjectured
asymptotic equivalence with 2^(1/4) times the square root of n.
-/

namespace OMA.S_oeis_a399998

open Filter
open scoped Topology

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 0 ∧ (∀ n, a (a n) ^ 2 ≤ n) ∧
      (∀ n, a (n + 1) = a (n - a (a n) ^ 2) + 1) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (Real.sqrt (Real.sqrt 2) * Real.sqrt n))
        atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a399998
