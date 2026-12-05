import Mathlib

/-!
# Convergence of two sequences from a prime recurrence

Source: https://mathoverflow.net/questions/338377
Credit: @datdzrgb

The function term is zero-indexed: term n is T_(n+1) in the source.
-/

namespace OMA.S_mo_338377

open Filter Topology

noncomputable def term : ℕ → ℝ
  | 0 => 1
  | n + 1 => term n ^ 2 - term n + (↑(n + 1) : ℝ) / Nat.nth Nat.Prime n

theorem main :
    (∃ a : ℝ, Tendsto (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * term n) atTop (𝓝 a)) ∧
      ∃ b : ℝ, Tendsto
        (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * term i ^ 2)
        atTop (𝓝 b) := by
  sorry

end OMA.S_mo_338377
