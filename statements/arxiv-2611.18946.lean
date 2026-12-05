import Mathlib

/-! # Cumulative flow in an energy storage schedule
Source: https://arxiv.org/abs/2611.18946, Section II-B, equation (2).
Authors: Chance Brainard, Kylind Reagan, Shaked Regev.
For each battery the state-of-charge recurrence makes the cumulative flow
between an initial time and a terminal time equal to the initial charge
minus the terminal charge. In particular it vanishes under the specified
terminal-charge condition. This concerns the storage constraints, not the
numerical error or complexity claims.
-/
namespace OMA.S_arxiv_2611_18946

theorem main : ∀ {ι : Type*} (charge flow : ι → ℕ → ℝ) (start n : ℕ),
    (∀ i k, k < n → charge i (start + k + 1) =
      charge i (start + k) - flow i (start + k + 1)) →
    ∀ i, (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) ∧
      (charge i (start + n) = charge i start →
        (∑ k ∈ Finset.range n, flow i (start + k + 1)) = 0) := by
  sorry

end OMA.S_arxiv_2611_18946