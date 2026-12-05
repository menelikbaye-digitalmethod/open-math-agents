import Mathlib

/-!
# The nth-root growth conjecture for OEIS A092687

Source: OEIS A092687, https://oeis.org/A092687.
The recurrence is the formula on the sequence page, with initial term 1
at index zero. In the conclusion the exponent is the real number 1/n.
-/

namespace OMA.S_oeis_a092687

open Finset Filter
open scoped Topology

theorem main :
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ n : ℕ, 0 < n →
        a n = ∑ k ∈ range (n/2+1), (n-k).choose k * 2^(n-2*k) * a k) →
      Tendsto (fun n : ℕ => (a n : ℝ)^((1:ℝ)/n)) atTop (𝓝 3) := by
  sorry

end OMA.S_oeis_a092687
